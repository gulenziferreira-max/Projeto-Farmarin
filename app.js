"use strict";

/* =====================================================================
   Farmarin Humanova — app.js (versão corrigida)

   Resumo do que mudou em relação à versão anterior:
   - Geocodificação de endereços (Nominatim/OSM) com confirmação, cache,
     limite de 1 consulta/segundo e opção de coordenadas manuais.
   - Checkout "tudo ou nada": valida tudo ANTES de mexer no estoque.
   - IDs de pedido únicos; valores monetários calculados em centavos.
   - Busca sem recriar o campo (cursor/acentos/teclado do celular) e sem
     diferenciar acentos ("fisiologico" encontra "fisiológico").
   - Foco do teclado preservado após cada ação; avisos no lugar de alert().
   - Mapa persistente (mantém zoom), enquadra origem+destino, atribuição OSM.
   - Dados sincronizados entre abas; dados antigos saneados e catálogo
     atualizado sem perder o estoque salvo.
   - Confirmação para cancelar/entregar; navegação por URL (#/pagina).
   ===================================================================== */

// ---------------------------------------------------------------------
// 1. Configuração e dados-base
// ---------------------------------------------------------------------

// Fonte da verdade para nome, categoria, tamanho e preço. O estoque vem do navegador.
const produtosIniciais = [
  { id: "soro-500", nome: "Soro fisiológico", categoria: "Soluções", tamanho: "500 mL", preco: 14.5, estoque: 148 },
  { id: "soro-250", nome: "Soro fisiológico", categoria: "Soluções", tamanho: "250 mL", preco: 9.8, estoque: 86 },
  { id: "soro-100", nome: "Soro fisiológico", categoria: "Soluções", tamanho: "100 mL", preco: 6.4, estoque: 115 },
  { id: "soro-ampola", nome: "Soro fisiológico", categoria: "Ampolas", tamanho: "Ampolas", preco: 3.9, estoque: 48 },
  { id: "ringer-500", nome: "Ringer com lactato", categoria: "Soluções", tamanho: "500 mL", preco: 18.9, estoque: 34 },
  { id: "ringer-250", nome: "Ringer com lactato", categoria: "Soluções", tamanho: "250 mL", preco: 12.7, estoque: 42 },
  { id: "ringer-100", nome: "Ringer com lactato", categoria: "Soluções", tamanho: "100 mL", preco: 8.5, estoque: 37 },
  { id: "ringer-ampola", nome: "Ringer com lactato", categoria: "Ampolas", tamanho: "Ampolas", preco: 4.8, estoque: 25 },
  { id: "glicose-500", nome: "Glicose", categoria: "Soluções", tamanho: "500 mL", preco: 16.2, estoque: 62 },
  { id: "glicose-250", nome: "Glicose", categoria: "Soluções", tamanho: "250 mL", preco: 11.0, estoque: 55 },
  { id: "glicose-100", nome: "Glicose", categoria: "Soluções", tamanho: "100 mL", preco: 7.6, estoque: 71 },
  { id: "glicose-ampola", nome: "Glicose", categoria: "Ampolas", tamanho: "Ampolas", preco: 4.2, estoque: 33 },
];

// Ponto de partida da farmácia. CONFIRA estas coordenadas no Google Maps:
// o centro de Arujá fica em torno de -23.396, -46.321.
const ORIGEM_FARMACIA = { lat: -23.3964, lng: -46.3736, nome: "Base Farmarin" };

const FRETE_CENTAVOS = 2500;

// Rotas reais pelas vias (OSRM público: gratuito, sem chave, apenas para testes).
// Para produção, trocar por OpenRouteService ou por um servidor OSRM próprio.
const OSRM_URL = "https://router.project-osrm.org/route/v1/driving";
const CHAVE_ROTAS = "farmarin-rotas-v1";
const MAX_ROTAS_SALVAS = 12;
const TEMPO_LIMITE_ROTA_MS = 8000;
const ESPERA_APOS_FALHA_ROTA_MS = 60000;
const rotasEmCache = new Map(); // chave -> { pontos, cumulativo, totalKm, distanciaKm, duracaoMin }
const rotasPendentes = new Set();
const rotasComFalha = new Map(); // chave -> instante da última falha
let rotasCarregadas = false;
const CHAVE_SALVAMENTO = "farmarin-ecommerce-v1";
const CHAVE_GEOCACHE = "farmarin-geocache-v1";
const CHAVE_CARRINHO_API = "farmarin-carrinho-api-v1";
// A política do Nominatim pede um contato para identificar o aplicativo. Preencha com seu e-mail.
const EMAIL_CONTATO_NOMINATIM = "";
const LIMITE_CACHE_GEO = 200;
const INTERVALO_MIN_GEO_MS = 1100; // a política permite no máximo 1 consulta por segundo
const TEMPO_LIMITE_GEO_MS = 10000;
const LIMITES_BRASIL = { latMin: -34, latMax: 6, lngMin: -74, lngMax: -34 };

const PAGINAS = ["inicio", "catalogo", "carrinho", "pedidos", "estoque"];
const TITULOS_PAGINAS = {
  inicio: "Resumo",
  catalogo: "Catálogo",
  carrinho: "Carrinho",
  pedidos: "Pedidos e Rotas",
  estoque: "Estoque",
};
const STATUS_VALIDOS = ["preparando", "transito", "entregue", "cancelado"];
const TEXTO_PADRAO_ROTA =
  'Selecione um pedido e clique em "Ver no mapa" ou "Avançar GPS (+25%)" para simular o trajeto.';

// ---------------------------------------------------------------------
// 2. Estado
// ---------------------------------------------------------------------

const areaPrincipal = document.querySelector("#conteudo");

let paginaAtual = paginaDoHash();
let filtroBusca = "";
let filtroCategoria = "todas";
let pedidoSelecionadoId = null;

// Rascunho do checkout: sobrevive a re-renderizações e à troca de página
let rascunho = rascunhoVazio();
let localizacao = null; // { chave, lat, lng, rotulo, origem, distanciaKm }
let erroGeo = "";
let geoEmAndamento = false;
let ultimaConsultaGeo = 0;

let ultimoSalvamentoOk = true;
let temporizadorAviso = null;
let erroSalvarAteMs = 0; // enquanto o aviso de "não foi possível salvar" está na tela, ele não é sobrescrito

let mapaInstancia = null;
let camadaMapa = null;
let pedidoEnquadrado = undefined;

let modoApi = false; // true = dados vêm do banco (ver seção 4b); precisa existir antes da primeira leitura/gravação
let dados = lerDados();
if (!armazenamentoTemDados()) salvarDados();

// ---------------------------------------------------------------------
// 3. Utilitários
// ---------------------------------------------------------------------

function rascunhoVazio() {
  return { hospital: "", endereco: "", cidade: "", coordenadas: "", previsao: "", motorista: "" };
}

function numeroFinito(valor) {
  return typeof valor === "number" && Number.isFinite(valor);
}

function coordenadaValida(ponto) {
  return Boolean(ponto) && numeroFinito(ponto.lat) && numeroFinito(ponto.lng) &&
    Math.abs(ponto.lat) <= 90 && Math.abs(ponto.lng) <= 180;
}

function dentroDoBrasil(lat, lng) {
  return Number.isFinite(lat) && Number.isFinite(lng) &&
    lat >= LIMITES_BRASIL.latMin && lat <= LIMITES_BRASIL.latMax &&
    lng >= LIMITES_BRASIL.lngMin && lng <= LIMITES_BRASIL.lngMax;
}

function protegerTexto(texto) {
  return String(texto ?? "").replace(/[&<>"']/g, (letra) => {
    const caracteres = { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" };
    return caracteres[letra];
  });
}

// Minúsculas, sem acentos e com espaços normalizados (usado em busca e chaves de cache)
function normalizarTexto(texto) {
  return String(texto ?? "")
    .normalize("NFD")
    .replace(/\p{Diacritic}/gu, "")
    .toLowerCase()
    .replace(/\s+/g, " ")
    .trim();
}

function formatarMoeda(valor) {
  return new Intl.NumberFormat("pt-BR", { style: "currency", currency: "BRL" }).format(Number(valor) || 0);
}

function formatarCentavos(centavos) {
  return formatarMoeda((Number(centavos) || 0) / 100);
}

// Dinheiro em centavos inteiros evita erros de ponto flutuante (0,1 + 0,2 ≠ 0,3)
function emCentavos(valor) {
  return Math.round((Number(valor) || 0) * 100);
}

function mostrarData(data) {
  if (!data) return "Ainda não informado";
  const objeto = new Date(data);
  if (Number.isNaN(objeto.getTime())) return "—";
  return new Intl.DateTimeFormat("pt-BR", {
    day: "2-digit",
    month: "2-digit",
    year: "2-digit",
    hour: "2-digit",
    minute: "2-digit",
  }).format(objeto);
}

function calcularTempo(inicio, fim) {
  if (!inicio) return "—";
  if (!fim) return "Em andamento";

  const minutos = Math.max(0, Math.round((new Date(fim) - new Date(inicio)) / 60000));
  const horas = Math.floor(minutos / 60);
  const minutosRestantes = minutos % 60;

  if (horas > 0) return `${horas} h ${minutosRestantes} min`;
  return `${minutosRestantes} min`;
}

function tempoPreparo(pedido) {
  if (pedido.saiuEm) return calcularTempo(pedido.criadoEm, pedido.saiuEm);
  if (pedido.status === "cancelado") {
    return pedido.canceladoEm ? calcularTempo(pedido.criadoEm, pedido.canceladoEm) : "—";
  }
  return calcularTempo(pedido.criadoEm, "");
}

function nomeDoStatus(status) {
  const nomes = {
    preparando: "Em preparação",
    transito: "Em rota (GPS simulado)",
    entregue: "Entregue",
    cancelado: "Cancelado",
  };
  return nomes[status] || status;
}

function dataHoraLocalAtual() {
  const agora = new Date();
  agora.setSeconds(0, 0);
  const dois = (n) => String(n).padStart(2, "0");
  return `${agora.getFullYear()}-${dois(agora.getMonth() + 1)}-${dois(agora.getDate())}T${dois(agora.getHours())}:${dois(agora.getMinutes())}`;
}

function distanciaKm(a, b) {
  const rad = (graus) => (graus * Math.PI) / 180;
  const raioTerra = 6371;
  const dLat = rad(b.lat - a.lat);
  const dLng = rad(b.lng - a.lng);
  const h = Math.sin(dLat / 2) ** 2 + Math.cos(rad(a.lat)) * Math.cos(rad(b.lat)) * Math.sin(dLng / 2) ** 2;
  return 2 * raioTerra * Math.asin(Math.min(1, Math.sqrt(h)));
}

function escaparSeletor(valor) {
  return String(valor).replace(/["\\]/g, "\\$&");
}

function gerarIdPedido() {
  const existentes = new Set(dados.pedidos.map((p) => p.id));
  for (let tentativa = 0; tentativa < 30; tentativa += 1) {
    let sufixo;
    if (globalThis.crypto && typeof globalThis.crypto.getRandomValues === "function") {
      const numero = new Uint32Array(1);
      globalThis.crypto.getRandomValues(numero);
      sufixo = numero[0].toString(36).toUpperCase().padStart(6, "0").slice(-6);
    } else {
      sufixo = Math.random().toString(36).slice(2, 8).toUpperCase().padEnd(6, "0");
    }
    const id = `FH-${sufixo}`;
    if (!existentes.has(id)) return id;
  }
  // Último recurso (praticamente impossível): base de tempo + contador até ser único
  const base = `FH-${Date.now().toString(36).toUpperCase()}`;
  let id = base;
  for (let n = 1; existentes.has(id); n += 1) id = `${base}-${n}`;
  return id;
}

function mostrarAviso(mensagem, tipo = "info", { critico = false } = {}) {
  // Um aviso comum não pode apagar o alerta de falha ao salvar (o usuário precisa vê-lo)
  if (!critico && Date.now() < erroSalvarAteMs) return;
  if (critico) erroSalvarAteMs = Date.now() + 7000;
  let elemento = document.querySelector("#aviso-global");
  if (!elemento) {
    elemento = document.createElement("div");
    elemento.id = "aviso-global";
    elemento.setAttribute("role", "status");
    elemento.setAttribute("aria-live", "polite");
    document.body.append(elemento);
  }
  elemento.textContent = mensagem;
  elemento.className = `aviso-global visivel${tipo === "erro" ? " aviso-erro" : tipo === "ok" ? " aviso-ok" : ""}`;
  clearTimeout(temporizadorAviso);
  temporizadorAviso = setTimeout(() => elemento.classList.remove("visivel"), tipo === "erro" ? 6000 : 3200);
}

function confirmarAcao(mensagem) {
  return window.confirm(mensagem);
}

// ---------------------------------------------------------------------
// 4. Persistência (localStorage) com saneamento
// ---------------------------------------------------------------------

function armazenamentoTemDados() {
  try {
    return localStorage.getItem(CHAVE_SALVAMENTO) !== null;
  } catch {
    return false;
  }
}

// O catálogo (nome, preço, categoria) vem do código; só o estoque vem do navegador.
// Assim, mudar um preço aqui vale para quem já tinha dados salvos.
function mesclarCatalogo(salvos) {
  const porId = new Map(
    (Array.isArray(salvos) ? salvos : [])
      .filter((p) => p && typeof p.id === "string")
      .map((p) => [p.id, p])
  );
  return produtosIniciais.map((base) => {
    const salvo = porId.get(base.id);
    const estoque = salvo && Number.isInteger(salvo.estoque) && salvo.estoque >= 0 ? salvo.estoque : base.estoque;
    return { ...base, estoque };
  });
}

function sanearPedido(p) {
  if (!p || typeof p !== "object" || typeof p.id !== "string" || !p.id) return null;
  const semDestino = !coordenadaValida(p.destino);
  const destino = semDestino
    ? { lat: ORIGEM_FARMACIA.lat, lng: ORIGEM_FARMACIA.lng }
    : { lat: p.destino.lat, lng: p.destino.lng };
  const posicaoAtual = coordenadaValida(p.posicaoAtual)
    ? { lat: p.posicaoAtual.lat, lng: p.posicaoAtual.lng }
    : { lat: ORIGEM_FARMACIA.lat, lng: ORIGEM_FARMACIA.lng };

  return {
    ...p,
    hospital: String(p.hospital ?? ""),
    endereco: String(p.endereco ?? ""),
    status: STATUS_VALIDOS.includes(p.status) ? p.status : "preparando",
    itens: Array.isArray(p.itens)
      ? p.itens.filter((i) => i && typeof i.produtoId === "string" && Number.isInteger(i.quantidade) && i.quantidade > 0)
      : [],
    total: numeroFinito(p.total) ? p.total : 0,
    progressoRota: numeroFinito(p.progressoRota) ? Math.min(100, Math.max(0, p.progressoRota)) : 0,
    destino,
    posicaoAtual,
    semDestino,
  };
}

function lerDados() {
  let bruto = null;
  try {
    const texto = localStorage.getItem(CHAVE_SALVAMENTO);
    if (texto) bruto = JSON.parse(texto);
  } catch (erro) {
    console.warn("Falha ao ler o armazenamento local; usando dados padrão:", erro);
  }
  if (!bruto || typeof bruto !== "object") bruto = {};

  const produtos = mesclarCatalogo(bruto.produtos);
  const idsProdutos = new Set(produtos.map((p) => p.id));
  const pedidos = Array.isArray(bruto.pedidos) ? bruto.pedidos.map(sanearPedido).filter(Boolean) : [];
  const carrinho = Array.isArray(bruto.carrinho)
    ? bruto.carrinho.filter(
        (i) => i && idsProdutos.has(i.produtoId) && Number.isInteger(i.quantidade) && i.quantidade > 0
      )
    : [];
  return { produtos, pedidos, carrinho };
}

function salvarDados() {
  try {
    // No modo servidor só o carrinho fica no navegador; pedidos e estoque vivem no banco.
    if (modoApi) localStorage.setItem(CHAVE_CARRINHO_API, JSON.stringify({ carrinho: dados.carrinho }));
    else localStorage.setItem(CHAVE_SALVAMENTO, JSON.stringify(dados));
    ultimoSalvamentoOk = true;
    return true;
  } catch (erro) {
    console.warn("Falha ao salvar no armazenamento local:", erro);
    if (ultimoSalvamentoOk) {
      mostrarAviso(
        "Não foi possível salvar os dados neste navegador (modo privado ou armazenamento cheio). As alterações podem ser perdidas ao recarregar.",
        "erro",
        { critico: true }
      );
    }
    ultimoSalvamentoOk = false;
    return false;
  }
}

// Antes de alterar algo, relê o armazenamento: outra aba pode ter mudado os dados.
// (Se o último salvamento falhou, a memória é a versão mais nova, então não relê.)
function sincronizarDados() {
  if (modoApi) {
    if (ultimoSalvamentoOk) dados.carrinho = lerCarrinhoApi();
    return;
  }
  if (ultimoSalvamentoOk) dados = lerDados();
}

// ---------------------------------------------------------------------
// 4b. Modo servidor (API Flask + MySQL)
//     Se a página for aberta por http://127.0.0.1:5000/ e a API responder,
//     pedidos, clientes e estoque passam a ser gravados no banco.
//     Sem API (arquivo aberto direto ou servidor estático), tudo segue
//     funcionando como antes, só no navegador (localStorage).
// ---------------------------------------------------------------------

const API_BASE = "/api";
const TEMPO_LIMITE_API_MS = 15000;
let apiPresente = false; // true = existe uma API (mesmo que o banco esteja fora do ar)
let operacaoEmAndamento = false;
let tokenApi = "";
try {
  tokenApi = sessionStorage.getItem("farmarin-api-token") || "";
} catch {
  tokenApi = "";
}

class ErroServidor extends Error {
  constructor(mensagem, status = 0, detalhe = null) {
    super(mensagem);
    this.name = "ErroServidor";
    this.status = status;
    this.detalhe = detalhe;
  }
}

async function chamarApi(caminho, { metodo = "GET", corpo, tempoMs = TEMPO_LIMITE_API_MS, jaPediuToken = false } = {}) {
  const cabecalhos = {};
  if (corpo !== undefined) cabecalhos["Content-Type"] = "application/json";
  if (tokenApi) cabecalhos["X-API-Token"] = tokenApi;
  const controle = new AbortController();
  const temporizador = setTimeout(() => controle.abort(), tempoMs);
  let resposta;
  try {
    resposta = await fetch(API_BASE + caminho, {
      method: metodo,
      headers: cabecalhos,
      body: corpo === undefined ? undefined : JSON.stringify(corpo),
      signal: controle.signal,
      cache: "no-store",
    });
  } catch {
    throw new ErroServidor("Não foi possível falar com o servidor. Confira se ele está ligado.", 0);
  } finally {
    clearTimeout(temporizador);
  }
  let json = null;
  try {
    json = await resposta.json();
  } catch {
    json = null;
  }
  if (resposta.status === 401 && !jaPediuToken && typeof window.prompt === "function") {
    const digitado = window.prompt("Informe o token da API (valor de API_TOKEN no arquivo .env):");
    if (digitado) {
      tokenApi = digitado.trim();
      try {
        sessionStorage.setItem("farmarin-api-token", tokenApi);
      } catch {
        /* sem sessionStorage: o token vale só até recarregar */
      }
      return chamarApi(caminho, { metodo, corpo, tempoMs, jaPediuToken: true });
    }
  }
  if (!resposta.ok) {
    throw new ErroServidor((json && json.erro) || `Erro ${resposta.status} do servidor.`, resposta.status, json && json.detalhe);
  }
  return json;
}

function dataDoServidor(texto) {
  return typeof texto === "string" && texto ? texto.replace(" ", "T") : "";
}

function produtoDoServidor(p) {
  return {
    id: String(p.sku),
    nome: String(p.nome),
    categoria: String(p.categoria),
    tamanho: String(p.tamanho),
    preco: Number(p.preco_centavos) / 100,
    estoque: Math.max(0, Math.trunc(Number(p.disponivel) || 0)),
  };
}

function pedidoDoServidor(s) {
  const progresso = Math.min(100, Math.max(0, Number(s.progresso) || 0));
  const destino = { lat: Number(s.lat), lng: Number(s.lng) };
  return sanearPedido({
    id: String(s.codigo),
    hospital: String(s.cliente),
    endereco: String(s.endereco ?? ""),
    cidade: "",
    motorista: s.motorista || "",
    itens: (s.itens || []).map((i) => ({
      produtoId: String(i.sku),
      nome: String(i.nome),
      tamanho: "",
      quantidade: Number(i.quantidade),
      precoUnitario: Number(i.preco_unitario_centavos) / 100,
    })),
    subtotal: Number(s.subtotal_centavos) / 100,
    frete: Number(s.frete_centavos) / 100,
    total: Number(s.total_centavos) / 100,
    status: s.status,
    progressoRota: progresso,
    origem: { lat: ORIGEM_FARMACIA.lat, lng: ORIGEM_FARMACIA.lng },
    destino,
    posicaoAtual: posicaoNoTrajeto({ destino }, progresso / 100),
    criadoEm: dataDoServidor(s.criado_em),
    previsao: dataDoServidor(s.previsao_entrega),
    saiuEm: dataDoServidor(s.saiu_em),
    entregueEm: dataDoServidor(s.entregue_em),
    canceladoEm: dataDoServidor(s.cancelado_em),
  });
}

function lerCarrinhoApi() {
  try {
    const bruto = JSON.parse(localStorage.getItem(CHAVE_CARRINHO_API) || "null");
    const ids = new Set(dados.produtos.map((p) => p.id));
    if (bruto && Array.isArray(bruto.carrinho)) {
      return bruto.carrinho.filter((i) => i && ids.has(i.produtoId) && Number.isInteger(i.quantidade) && i.quantidade > 0);
    }
  } catch {
    /* carrinho ilegível: começa vazio */
  }
  return [];
}

async function carregarDoServidor() {
  const [resProdutos, resPedidos] = await Promise.all([chamarApi("/produtos"), chamarApi("/pedidos")]);
  dados.produtos = resProdutos.produtos.map(produtoDoServidor);
  dados.pedidos = resPedidos.pedidos.map(pedidoDoServidor).filter(Boolean);
  // O carrinho continua local, mas só com itens que ainda existem e cabem no estoque atual
  dados.carrinho = lerCarrinhoApi()
    .map((i) => ({ ...i, quantidade: Math.min(i.quantidade, encontrarProduto(i.produtoId)?.estoque ?? 0) }))
    .filter((i) => i.quantidade > 0);
  salvarDados();
}

// Só tenta o servidor quando a página veio de http(s). Acrescentar ?modo=local ao endereço força o modo só-navegador.
function podeUsarServidor() {
  return /^https?:$/.test(location.protocol) && new URLSearchParams(location.search).get("modo") !== "local";
}

async function iniciarModoApi() {
  if (!podeUsarServidor()) return;
  let saude;
  try {
    saude = await chamarApi("/saude", { tempoMs: 4000 });
  } catch (erro) {
    if (erro.status !== 503) return; // sem API: segue só com o navegador
    apiPresente = true;
    mostrarAviso("O banco de dados está fora do ar. Nada será gravado até ele voltar.", "erro", { critico: true });
    return;
  }
  apiPresente = true;
  if (saude.banco !== "ok") return;
  try {
    modoApi = true;
    await carregarDoServidor();
  } catch (erro) {
    modoApi = false;
    mostrarAviso(`Não foi possível carregar os dados do servidor: ${erro.message}`, "erro", { critico: true });
  }
}

// Executa uma operação no servidor, recarrega os dados e redesenha.
// Retorna true se deu certo. Só uma operação por vez (evita clique duplo).
async function operarServidor(funcao) {
  if (operacaoEmAndamento) {
    mostrarAviso("Aguarde a operação anterior terminar.");
    return false;
  }
  operacaoEmAndamento = true;
  document.body.setAttribute("aria-busy", "true");
  try {
    await funcao();
    await carregarDoServidor();
    atualizarPaginaAtual();
    return true;
  } catch (erro) {
    mostrarAviso(erro instanceof ErroServidor ? erro.message : "Falha inesperada. Nada foi alterado.", "erro");
    try {
      await carregarDoServidor();
      atualizarPaginaAtual();
    } catch {
      /* servidor fora do ar: mantém a tela atual */
    }
    return false;
  } finally {
    operacaoEmAndamento = false;
    document.body.removeAttribute("aria-busy");
  }
}

function bloquearSemServidor() {
  if (apiPresente && !modoApi) {
    mostrarAviso("Servidor/banco indisponível. Recarregue a página quando ele voltar. Nada foi salvo.", "erro");
    return true;
  }
  return false;
}

// ---------------------------------------------------------------------
// 5. Geocodificação (Nominatim / OpenStreetMap)
// ---------------------------------------------------------------------

function lerCacheGeo() {
  try {
    const valor = JSON.parse(localStorage.getItem(CHAVE_GEOCACHE));
    return Array.isArray(valor) ? valor.filter((e) => e && typeof e.chave === "string" && Number.isFinite(e.lat) && Number.isFinite(e.lng)) : [];
  } catch {
    return [];
  }
}

function gravarCacheGeo(cache) {
  const recorte = cache.length > LIMITE_CACHE_GEO ? cache.slice(cache.length - LIMITE_CACHE_GEO) : cache;
  try {
    localStorage.setItem(CHAVE_GEOCACHE, JSON.stringify(recorte));
  } catch {
    /* o cache é opcional */
  }
}

const esperar = (ms) => new Promise((resolver) => setTimeout(resolver, ms));

async function consultarNominatim(texto) {
  // Respeita o limite de 1 consulta por segundo da política de uso
  const espera = INTERVALO_MIN_GEO_MS - (Date.now() - ultimaConsultaGeo);
  if (espera > 0) await esperar(espera);
  ultimaConsultaGeo = Date.now();

  const parametros = new URLSearchParams({
    q: texto,
    format: "jsonv2",
    countrycodes: "br",
    limit: "1",
    "accept-language": "pt-BR",
  });
  if (EMAIL_CONTATO_NOMINATIM) parametros.set("email", EMAIL_CONTATO_NOMINATIM);

  const controle = new AbortController();
  const limite = setTimeout(() => controle.abort(), TEMPO_LIMITE_GEO_MS);
  try {
    const resposta = await fetch(`https://nominatim.openstreetmap.org/search?${parametros}`, {
      headers: { Accept: "application/json" },
      signal: controle.signal,
    });
    if (!resposta.ok) {
      throw new Error(
        resposta.status === 429
          ? "Muitas consultas seguidas ao serviço de endereços. Aguarde alguns segundos e tente de novo."
          : `O serviço de endereços está indisponível no momento (erro ${resposta.status}).`
      );
    }
    try {
      return await resposta.json();
    } catch {
      throw new Error("O serviço de endereços devolveu uma resposta inesperada.");
    }
  } catch (erro) {
    if (erro && erro.name === "AbortError") {
      throw new Error("A busca do endereço demorou demais. Tente novamente.");
    }
    if (erro && erro.name === "TypeError") {
      throw new Error("Sem conexão com o serviço de endereços. Verifique a internet ou informe as coordenadas manualmente.");
    }
    throw erro;
  } finally {
    clearTimeout(limite);
  }
}

async function geocodificarEndereco(texto) {
  const chave = normalizarTexto(texto);
  const cache = lerCacheGeo();
  const emCache = cache.find((entrada) => entrada.chave === chave);
  if (emCache) return { lat: emCache.lat, lng: emCache.lng, rotulo: emCache.rotulo };

  const lista = await consultarNominatim(texto);
  if (!Array.isArray(lista) || lista.length === 0) return null;

  // A API devolve latitude/longitude como TEXTO e o campo da longitude se chama "lon"
  const lat = Number.parseFloat(lista[0].lat);
  const lng = Number.parseFloat(lista[0].lon);
  if (!dentroDoBrasil(lat, lng)) return null;

  const achado = { lat, lng, rotulo: String(lista[0].display_name ?? texto) };
  cache.push({ chave, ...achado, ts: Date.now() });
  gravarCacheGeo(cache);
  return achado;
}

function interpretarCoordenadas(texto) {
  const partes = /^\s*(-?\d{1,3}(?:\.\d+)?)\s*[,;]\s*(-?\d{1,3}(?:\.\d+)?)\s*$/.exec(String(texto));
  if (!partes) return null;
  const lat = Number.parseFloat(partes[1]);
  const lng = Number.parseFloat(partes[2]);
  return dentroDoBrasil(lat, lng) ? { lat, lng } : null;
}

// Identifica "para qual endereço" a localização foi feita
function chaveLocalizacao(valores) {
  return [
    normalizarTexto(valores.endereco),
    normalizarTexto(valores.cidade),
    String(valores.coordenadas ?? "").replace(/\s+/g, ""),
  ].join("|");
}

function localizacaoConfere(valores) {
  return Boolean(localizacao) && localizacao.chave === chaveLocalizacao(valores);
}

function descreverEstadoGeo() {
  if (geoEmAndamento) return { texto: "Buscando o endereço…", tipo: "aviso" };
  if (erroGeo) return { texto: erroGeo, tipo: "erro" };
  if (localizacao) {
    if (localizacaoConfere(rascunho)) {
      const origem =
        localizacao.origem === "manual" ? "Coordenadas informadas manualmente" : `Encontrado: ${localizacao.rotulo}`;
      const rotaLocal = obterRota({ lat: localizacao.lat, lng: localizacao.lng });
      const km = (rotaLocal ? rotaLocal.distanciaKm : localizacao.distanciaKm).toLocaleString("pt-BR", {
        maximumFractionDigits: 1,
      });
      const tipoDistancia = rotaLocal ? "pelas vias (OSRM)" : "em linha reta";
      return {
        texto: `${origem} · ≈ ${km} km da base, ${tipoDistancia}. Confira se é o local certo antes de confirmar o pedido.`,
        tipo: "ok",
      };
    }
    return {
      texto: "O endereço foi alterado depois da localização. Clique em “Localizar endereço no mapa” novamente.",
      tipo: "aviso",
    };
  }
  return {
    texto: "Preencha o endereço e a cidade e clique em “Localizar endereço no mapa” para confirmar o destino.",
    tipo: "aviso",
  };
}

function pintarGeo() {
  const saida = document.querySelector("#resultado-geo");
  if (saida) {
    const estado = descreverEstadoGeo();
    saida.textContent = estado.texto;
    saida.className = `aviso${estado.tipo === "ok" ? " geo-ok" : estado.tipo === "erro" ? " geo-erro" : ""}`;
  }
  const botao = document.querySelector('[data-acao="localizar-endereco"]');
  if (botao) botao.disabled = geoEmAndamento;
}

function lerValoresFormulario(formulario) {
  const campos = new FormData(formulario);
  const pegar = (nome) => String(campos.get(nome) ?? "").trim();
  return {
    hospital: pegar("hospital"),
    endereco: pegar("endereco"),
    cidade: pegar("cidade"),
    coordenadas: pegar("coordenadas"),
    previsao: pegar("previsao"),
    motorista: pegar("motorista"),
  };
}

async function localizarEndereco() {
  if (geoEmAndamento) return;

  const formulario = document.querySelector("#formulario-checkout");
  const valores = formulario ? lerValoresFormulario(formulario) : { ...rascunho };
  Object.assign(rascunho, valores);

  erroGeo = "";
  if (!valores.coordenadas && (!valores.endereco || !valores.cidade)) {
    erroGeo = "Preencha o endereço e a cidade antes de localizar.";
    pintarGeo();
    return;
  }

  const chave = chaveLocalizacao(valores);
  geoEmAndamento = true;
  pintarGeo();

  try {
    let achado;
    if (valores.coordenadas) {
      const par = interpretarCoordenadas(valores.coordenadas);
      if (!par) throw new Error('Coordenadas inválidas. Use o formato "-23.5614, -46.6558" (ponto decimal, dentro do Brasil).');
      achado = { ...par, rotulo: "Coordenadas informadas manualmente", origem: "manual" };
    } else {
      const encontrado = await geocodificarEndereco(`${valores.endereco}, ${valores.cidade}, Brasil`);
      if (!encontrado) {
        throw new Error(
          "Endereço não encontrado. Remova complementos (sala, andar), confira a cidade ou informe as coordenadas manualmente."
        );
      }
      achado = { ...encontrado, origem: "nominatim" };
    }
    localizacao = { chave, ...achado, distanciaKm: distanciaKm(ORIGEM_FARMACIA, achado) };
    solicitarRota({ lat: achado.lat, lng: achado.lng }); // distância por rua, usada ao gravar o pedido
  } catch (erro) {
    localizacao = null;
    erroGeo = erro && erro.message ? erro.message : "Não foi possível localizar o endereço.";
  } finally {
    geoEmAndamento = false;
    pintarGeo();
  }
}

// ---------------------------------------------------------------------
// 6. Regras de negócio
// ---------------------------------------------------------------------

function encontrarProduto(id) {
  return dados.produtos.find((produto) => produto.id === id);
}

function totalItensCarrinho() {
  return dados.carrinho.reduce((soma, item) => soma + item.quantidade, 0);
}

function atualizarContadorCarrinho() {
  const span = document.querySelector("#contador-carrinho");
  if (span) span.textContent = String(totalItensCarrinho());
}

function calcularCarrinho() {
  let subtotalCentavos = 0;
  const linhas = [];
  for (const item of dados.carrinho) {
    const produto = encontrarProduto(item.produtoId);
    if (!produto) continue;
    const totalCentavos = emCentavos(produto.preco) * item.quantidade;
    subtotalCentavos += totalCentavos;
    linhas.push({ item, produto, totalCentavos });
  }
  const freteCentavos = subtotalCentavos > 0 ? FRETE_CENTAVOS : 0;
  return { linhas, subtotalCentavos, freteCentavos, totalCentavos: subtotalCentavos + freteCentavos };
}

function adicionarAoCarrinho(produtoId, quantidade = 1) {
  const produto = encontrarProduto(produtoId);
  if (!produto || produto.estoque <= 0) return { ok: false, msg: "Produto sem estoque." };

  const itemExistente = dados.carrinho.find((i) => i.produtoId === produtoId);
  const qtdDesejada = (itemExistente ? itemExistente.quantidade : 0) + quantidade;

  if (qtdDesejada > produto.estoque) {
    return { ok: false, msg: `Estoque máximo disponível: ${produto.estoque} un.` };
  }

  if (itemExistente) itemExistente.quantidade = qtdDesejada;
  else dados.carrinho.push({ produtoId, quantidade });

  salvarDados();
  return { ok: true, msg: `${produto.nome} (${produto.tamanho}) adicionado ao carrinho.` };
}

function alterarQuantidadeCarrinho(produtoId, delta) {
  const item = dados.carrinho.find((i) => i.produtoId === produtoId);
  const produto = encontrarProduto(produtoId);
  if (!item || !produto) return { ok: false, msg: "Item não encontrado no carrinho." };

  const novaQtd = item.quantidade + delta;
  if (novaQtd <= 0) {
    dados.carrinho = dados.carrinho.filter((i) => i.produtoId !== produtoId);
  } else if (novaQtd <= produto.estoque) {
    item.quantidade = novaQtd;
  } else {
    return { ok: false, msg: `Estoque máximo disponível: ${produto.estoque} un.` };
  }
  salvarDados();
  return { ok: true, msg: "" };
}

function removerDoCarrinho(produtoId) {
  dados.carrinho = dados.carrinho.filter((i) => i.produtoId !== produtoId);
  salvarDados();
}

function cancelarPedido(pedidoId) {
  const pedido = dados.pedidos.find((p) => p.id === pedidoId);
  if (!pedido || pedido.status === "entregue" || pedido.status === "cancelado") return false;

  pedido.itens.forEach((item) => {
    const produto = encontrarProduto(item.produtoId);
    if (produto) produto.estoque += item.quantidade;
  });

  pedido.status = "cancelado";
  pedido.canceladoEm = new Date().toISOString();
  salvarDados();
  return true;
}

function chaveRota(destino) {
  const f = (n) => Number(n).toFixed(5);
  return `${f(ORIGEM_FARMACIA.lat)},${f(ORIGEM_FARMACIA.lng)}>${f(destino.lat)},${f(destino.lng)}`;
}

function rotaDePontos(pontos, distanciaKmServico, duracaoMin) {
  // pontos = [[lat, lng], ...]; cumulativo[i] = km acumulados até o ponto i
  const cumulativo = [0];
  for (let i = 1; i < pontos.length; i += 1) {
    cumulativo.push(
      cumulativo[i - 1] +
        distanciaKm({ lat: pontos[i - 1][0], lng: pontos[i - 1][1] }, { lat: pontos[i][0], lng: pontos[i][1] })
    );
  }
  const totalKm = cumulativo[cumulativo.length - 1];
  return {
    pontos,
    cumulativo,
    totalKm,
    distanciaKm: Number.isFinite(distanciaKmServico) && distanciaKmServico > 0 ? distanciaKmServico : totalKm,
    duracaoMin: Number.isFinite(duracaoMin) ? duracaoMin : null,
  };
}

function carregarRotasSalvas() {
  if (rotasCarregadas) return;
  rotasCarregadas = true;
  try {
    const salvo = JSON.parse(localStorage.getItem(CHAVE_ROTAS) || "[]");
    if (!Array.isArray(salvo)) return;
    for (const item of salvo) {
      if (!item || typeof item.chave !== "string" || !Array.isArray(item.pontos) || item.pontos.length < 2) continue;
      const valido = item.pontos.every((p) => Array.isArray(p) && Number.isFinite(p[0]) && Number.isFinite(p[1]));
      if (valido) rotasEmCache.set(item.chave, rotaDePontos(item.pontos, item.distanciaKm, item.duracaoMin));
    }
  } catch {
    /* o cache de rotas é opcional */
  }
}

function salvarRotas() {
  try {
    const recentes = [...rotasEmCache.entries()].slice(-MAX_ROTAS_SALVAS).map(([chave, r]) => ({
      chave,
      pontos: r.pontos.map((p) => [Math.round(p[0] * 1e5) / 1e5, Math.round(p[1] * 1e5) / 1e5]),
      distanciaKm: r.distanciaKm,
      duracaoMin: r.duracaoMin,
    }));
    localStorage.setItem(CHAVE_ROTAS, JSON.stringify(recentes));
  } catch {
    /* sem espaço ou sem localStorage: segue só com o cache em memória */
  }
}

function obterRota(destino) {
  if (!destino || !Number.isFinite(destino.lat) || !Number.isFinite(destino.lng)) return null;
  carregarRotasSalvas();
  return rotasEmCache.get(chaveRota(destino)) || null;
}

async function buscarRotaOsrm(destino) {
  const controle = new AbortController();
  const temporizador = setTimeout(() => controle.abort(), TEMPO_LIMITE_ROTA_MS);
  try {
    // OSRM usa a ordem longitude,latitude; o Leaflet usa latitude,longitude.
    const url = `${OSRM_URL}/${ORIGEM_FARMACIA.lng},${ORIGEM_FARMACIA.lat};${destino.lng},${destino.lat}?overview=full&geometries=geojson`;
    const resposta = await fetch(url, { signal: controle.signal });
    if (!resposta.ok) throw new Error(`OSRM respondeu ${resposta.status}`);
    const json = await resposta.json();
    const rota = json && json.code === "Ok" && Array.isArray(json.routes) ? json.routes[0] : null;
    const coordenadas = rota && rota.geometry ? rota.geometry.coordinates : null;
    if (!Array.isArray(coordenadas) || coordenadas.length < 2) throw new Error("OSRM não devolveu uma rota");
    // A rota começa/termina na via mais próxima; ligamos às posições reais da base e do destino.
    const pontos = [[ORIGEM_FARMACIA.lat, ORIGEM_FARMACIA.lng]];
    for (const c of coordenadas) {
      if (Array.isArray(c) && Number.isFinite(c[0]) && Number.isFinite(c[1])) pontos.push([c[1], c[0]]);
    }
    pontos.push([destino.lat, destino.lng]);
    return rotaDePontos(pontos, Number(rota.distance) / 1000, Number(rota.duration) / 60);
  } finally {
    clearTimeout(temporizador);
  }
}

function solicitarRota(destino) {
  if (!destino || !Number.isFinite(destino.lat) || !Number.isFinite(destino.lng)) return;
  if (distanciaKm(ORIGEM_FARMACIA, destino) < 0.05) return; // destino igual à base: nada a traçar
  carregarRotasSalvas();
  const chave = chaveRota(destino);
  if (rotasEmCache.has(chave) || rotasPendentes.has(chave)) return;
  const falhouEm = rotasComFalha.get(chave);
  if (falhouEm && Date.now() - falhouEm < ESPERA_APOS_FALHA_ROTA_MS) return;
  rotasPendentes.add(chave);
  buscarRotaOsrm(destino)
    .then((rota) => {
      rotasEmCache.set(chave, rota);
      rotasComFalha.delete(chave);
      salvarRotas();
    })
    .catch((erro) => {
      rotasComFalha.set(chave, Date.now());
      console.warn("Rota pelas vias indisponível; usando linha reta:", erro);
    })
    .finally(() => {
      rotasPendentes.delete(chave);
      atualizarMapa();
      pintarGeo();
    });
}

// Espera (até limiteMs) a rota pelas vias ficar pronta; sem rota, quem chama usa a linha reta.
async function aguardarRota(destino, limiteMs = 4000) {
  solicitarRota(destino);
  const inicio = Date.now();
  while (!obterRota(destino) && rotasPendentes.has(chaveRota(destino)) && Date.now() - inicio < limiteMs) {
    await new Promise((resolver) => setTimeout(resolver, 150));
  }
  return obterRota(destino);
}

function posicaoNoTrajeto(pedido, fracao) {
  const f = Math.min(1, Math.max(0, Number(fracao) || 0));
  const rota = obterRota(pedido.destino);
  if (rota && rota.totalKm > 0) {
    // Anda pela rota real, proporcionalmente à distância percorrida
    const alvo = rota.totalKm * f;
    let i = 1;
    while (i < rota.cumulativo.length - 1 && rota.cumulativo[i] < alvo) i += 1;
    const inicio = rota.cumulativo[i - 1];
    const fim = rota.cumulativo[i];
    const t = fim > inicio ? (alvo - inicio) / (fim - inicio) : 0;
    const a = rota.pontos[i - 1];
    const b = rota.pontos[i];
    return { lat: a[0] + (b[0] - a[0]) * t, lng: a[1] + (b[1] - a[1]) * t };
  }
  // Sem rota (serviço fora do ar ou ainda carregando): linha reta, como antes
  return {
    lat: ORIGEM_FARMACIA.lat + (pedido.destino.lat - ORIGEM_FARMACIA.lat) * f,
    lng: ORIGEM_FARMACIA.lng + (pedido.destino.lng - ORIGEM_FARMACIA.lng) * f,
  };
}

function iniciarRota(pedido) {
  pedido.status = "transito";
  pedido.saiuEm = new Date().toISOString();
  pedido.progressoRota = pedido.progressoRota || 0;
  pedido.posicaoAtual = posicaoNoTrajeto(pedido, pedido.progressoRota / 100);
}

function avancarProgressoRota(pedido) {
  if (pedido.status !== "transito") return;
  pedido.progressoRota = Math.min(100, (pedido.progressoRota || 0) + 25);
  pedido.posicaoAtual = posicaoNoTrajeto(pedido, pedido.progressoRota / 100);

  if (pedido.progressoRota >= 100) {
    pedido.status = "entregue";
    pedido.entregueEm = new Date().toISOString();
  }
}

function confirmarEntrega(pedido) {
  pedido.status = "entregue";
  pedido.progressoRota = 100;
  pedido.posicaoAtual = { lat: pedido.destino.lat, lng: pedido.destino.lng };
  pedido.entregueEm = new Date().toISOString();
}

function pedidoSelecionado() {
  let pedido = dados.pedidos.find((p) => p.id === pedidoSelecionadoId);
  if (!pedido && dados.pedidos.length > 0) {
    pedido = dados.pedidos[0];
    pedidoSelecionadoId = pedido.id;
  }
  return pedido;
}

// ---------------------------------------------------------------------
// 7. Desenho das páginas
// ---------------------------------------------------------------------

function desenharResumo() {
  const emAberto = dados.pedidos.filter((p) => p.status === "preparando" || p.status === "transito");
  const emTransito = dados.pedidos.filter((p) => p.status === "transito");
  const volumeCentavos = dados.pedidos
    .filter((p) => p.status !== "cancelado")
    .reduce((acc, p) => acc + emCentavos(p.total), 0);

  return `
    <h1>Resumo da operação</h1>
    <p class="ajuda">E-commerce, estoque, pedidos e acompanhamento de rotas.</p>
    <section class="grade">
      <div class="cartao"><div>Pedidos em aberto</div><div class="numero">${emAberto.length}</div></div>
      <div class="cartao"><div>Entregas em rota</div><div class="numero">${emTransito.length}</div></div>
      <div class="cartao"><div>Itens no catálogo</div><div class="numero">${dados.produtos.length}</div></div>
      <div class="cartao"><div>Volume de pedidos (com frete)</div><div class="numero">${formatarCentavos(volumeCentavos)}</div></div>
    </section>
    <section class="painel">
      <h2>Pedidos recentes</h2>
      <div class="lista-pedidos">
        ${dados.pedidos.slice(0, 3).map(desenharPedido).join("") || "<p>Nenhum pedido registrado ainda.</p>"}
      </div>
    </section>
  `;
}

// ----- Catálogo -----

function filtrarProdutos() {
  const termos = normalizarTexto(filtroBusca).split(" ").filter(Boolean);
  return dados.produtos.filter((p) => {
    const alvo = normalizarTexto(`${p.nome} ${p.tamanho} ${p.categoria}`);
    const passaBusca = termos.every((termo) => alvo.includes(termo));
    const passaCategoria = filtroCategoria === "todas" || p.categoria === filtroCategoria;
    return passaBusca && passaCategoria;
  });
}

function desenharGradeCatalogo(produtos) {
  if (produtos.length === 0) return "<p>Nenhum produto encontrado com esse filtro.</p>";
  return produtos
    .map(
      (p) => `
      <article class="produto-card">
        <h3>${protegerTexto(p.nome)}</h3>
        <p class="ajuda compacto">${protegerTexto(p.categoria)} · ${protegerTexto(p.tamanho)}</p>
        <div class="preco">${formatarMoeda(p.preco)}</div>
        <p>Estoque disponível: <strong>${p.estoque} un.</strong></p>
        <button
          type="button"
          class="botao"
          data-acao="add-carrinho"
          data-id="${protegerTexto(p.id)}"
          ${p.estoque <= 0 ? "disabled" : ""}
        >
          ${p.estoque > 0 ? "Adicionar ao carrinho" : "Sem estoque"}
        </button>
      </article>
    `
    )
    .join("");
}

function textoContagemCatalogo(quantidade) {
  return `${quantidade} ${quantidade === 1 ? "produto encontrado" : "produtos encontrados"}`;
}

function desenharCatalogo() {
  const categorias = ["todas", ...new Set(dados.produtos.map((p) => p.categoria))];
  const filtrados = filtrarProdutos();

  return `
    <h1>Catálogo</h1>
    <p class="ajuda">Busque apresentações, filtre por categoria e adicione ao carrinho.</p>
    <section class="painel">
      <div class="barra-filtros">
        <input
          type="search"
          id="campo-busca"
          aria-label="Buscar produto"
          autocomplete="off"
          placeholder="Buscar por nome ou apresentação (ex.: 500 mL, Ampolas)..."
          value="${protegerTexto(filtroBusca)}"
        />
        <select id="filtro-categoria" aria-label="Filtrar por categoria">
          ${categorias
            .map(
              (cat) => `<option value="${protegerTexto(cat)}" ${filtroCategoria === cat ? "selected" : ""}>${
                cat === "todas" ? "Todas as categorias" : protegerTexto(cat)
              }</option>`
            )
            .join("")}
        </select>
      </div>
      <p class="contagem" id="contagem-catalogo" aria-live="polite">${textoContagemCatalogo(filtrados.length)}</p>
      <div class="grade-catalogo" id="grade-catalogo">${desenharGradeCatalogo(filtrados)}</div>
    </section>
  `;
}

// Atualiza só a lista: o campo de busca NÃO é recriado (mantém cursor, acentos e teclado do celular)
function atualizarGradeCatalogo() {
  const grade = document.querySelector("#grade-catalogo");
  if (!grade) return;
  const filtrados = filtrarProdutos();
  grade.innerHTML = desenharGradeCatalogo(filtrados);
  const contagem = document.querySelector("#contagem-catalogo");
  if (contagem) contagem.textContent = textoContagemCatalogo(filtrados.length);
}

// ----- Carrinho e checkout -----

function desenharItensCarrinho() {
  const { linhas, subtotalCentavos, freteCentavos, totalCentavos } = calcularCarrinho();

  const linhasHtml = linhas
    .map(
      ({ item, produto, totalCentavos: totalItem }) => `
        <div class="estoque-linha">
          <div>
            <strong>${protegerTexto(produto.nome)}</strong> · ${protegerTexto(produto.tamanho)}<br>
            <small>${formatarMoeda(produto.preco)} un. · Subtotal: ${formatarCentavos(totalItem)}</small>
          </div>
          <div class="estoque-botoes">
            <button type="button" class="botao claro" data-acao="qtd-carrinho" data-delta="-1" data-id="${protegerTexto(produto.id)}" aria-label="Diminuir quantidade de ${protegerTexto(produto.nome)} ${protegerTexto(produto.tamanho)}">−</button>
            <span><strong>${item.quantidade}</strong></span>
            <button type="button" class="botao claro" data-acao="qtd-carrinho" data-delta="1" data-id="${protegerTexto(produto.id)}" aria-label="Aumentar quantidade de ${protegerTexto(produto.nome)} ${protegerTexto(produto.tamanho)}">+</button>
            <button type="button" class="botao claro" data-acao="remover-carrinho" data-id="${protegerTexto(produto.id)}" aria-label="Remover ${protegerTexto(produto.nome)} ${protegerTexto(produto.tamanho)} do carrinho">Remover</button>
          </div>
        </div>
      `
    )
    .join("");

  return `
    <h2>Itens selecionados</h2>
    ${linhasHtml || "<p>Seu carrinho está vazio. Vá até o Catálogo para adicionar produtos.</p>"}
    <p>
      Subtotal: <strong>${formatarCentavos(subtotalCentavos)}</strong> ·
      Frete: <strong>${formatarCentavos(freteCentavos)}</strong> ·
      Total: <strong>${formatarCentavos(totalCentavos)}</strong>
    </p>
  `;
}

function desenharFormularioCheckout() {
  const estado = descreverEstadoGeo();
  const classeGeo = estado.tipo === "ok" ? " geo-ok" : estado.tipo === "erro" ? " geo-erro" : "";
  return `
    <h2>Finalizar pedido</h2>
    <form id="formulario-checkout">
      <div class="grade-formulario">
        <label>Hospital / Cliente
          <input name="hospital" required autocomplete="off" placeholder="Ex.: Hospital Santa Clara" value="${protegerTexto(rascunho.hospital)}">
        </label>
        <label>Endereço de entrega
          <input name="endereco" required autocomplete="off" placeholder="Ex.: Av. Paulista, 1000" value="${protegerTexto(rascunho.endereco)}">
        </label>
        <label>Cidade / UF
          <input name="cidade" required autocomplete="off" placeholder="Ex.: São Paulo / SP" value="${protegerTexto(rascunho.cidade)}">
        </label>
        <label>Coordenadas (opcional)
          <input name="coordenadas" autocomplete="off" inputmode="decimal" placeholder="Ex.: -23.5614, -46.6558" value="${protegerTexto(rascunho.coordenadas)}">
          <span class="dica">Se preenchidas, são usadas no lugar da busca pelo endereço (útil quando o mapa erra o local).</span>
        </label>
        <label>Previsão de entrega
          <input name="previsao" type="datetime-local" required min="${dataHoraLocalAtual()}" value="${protegerTexto(rascunho.previsao)}">
        </label>
        <label>Motorista / Veículo
          <input name="motorista" autocomplete="off" placeholder="Ex.: Carlos · Van 02" value="${protegerTexto(rascunho.motorista)}">
        </label>
      </div>
      <div class="linha-geo">
        <button type="button" class="botao claro" data-acao="localizar-endereco" ${geoEmAndamento ? "disabled" : ""}>
          Localizar endereço no mapa
        </button>
        <p class="aviso${classeGeo}" id="resultado-geo" role="status">${protegerTexto(estado.texto)}</p>
      </div>
      <p class="erro" id="mensagem-erro" role="alert"></p>
      <button type="submit" class="botao vermelho">Confirmar pedido</button>
    </form>
  `;
}

function desenharCarrinho() {
  return `
    <h1>Carrinho e Checkout</h1>
    <p class="ajuda">Revise os itens, informe o destino e conclua o pedido.</p>
    <section class="painel" id="painel-carrinho">${desenharItensCarrinho()}</section>
    <section class="painel">${desenharFormularioCheckout()}</section>
  `;
}

// Atualiza só os itens/totais: o formulário de checkout (e o que já foi digitado) não é recriado
function atualizarPainelCarrinho() {
  const painel = document.querySelector("#painel-carrinho");
  if (painel) painel.innerHTML = desenharItensCarrinho();
}

// ----- Pedidos e rotas -----

function desenharPedido(pedido) {
  const resumoItens = pedido.itens
    .map((item) => {
      const produto = encontrarProduto(item.produtoId);
      const nome = item.nome ?? produto?.nome ?? item.produtoId;
      const tamanho = item.tamanho ?? produto?.tamanho;
      return `${nome}${tamanho ? ` (${tamanho})` : ""} × ${item.quantidade}`;
    })
    .join(", ");
  const destinoTexto = [pedido.endereco, pedido.cidade].filter(Boolean).join(" — ") || "Não informado";
  const selecionado = pedido.id === pedidoSelecionadoId;
  const emAberto = pedido.status === "preparando" || pedido.status === "transito";

  return `
    <article class="pedido${selecionado ? " selecionado" : ""}"${selecionado ? ' aria-current="true"' : ""}>
      <h3>${protegerTexto(pedido.hospital)} <small class="pedido-id">(#${protegerTexto(pedido.id)})</small></h3>
      <p>${protegerTexto(resumoItens)} · Total: <strong>${formatarMoeda(pedido.total)}</strong></p>
      <p class="ajuda destino">Destino: ${protegerTexto(destinoTexto)}${pedido.semDestino ? " (destino não localizado)" : ""} · Progresso da rota: <strong>${pedido.progressoRota || 0}%</strong></p>
      <span class="status status-${protegerTexto(pedido.status)}">${nomeDoStatus(pedido.status)}</span>
      <div class="tempos">
        <span>Preparo: ${tempoPreparo(pedido)}</span>
        <span>Saída: ${mostrarData(pedido.saiuEm)}</span>
        <span>Previsão: ${mostrarData(pedido.previsao)}</span>
        ${pedido.entregueEm ? `<span>Entrega: ${mostrarData(pedido.entregueEm)} · Rota: ${calcularTempo(pedido.saiuEm, pedido.entregueEm)}</span>` : ""}
        ${pedido.canceladoEm ? `<span>Cancelado em: ${mostrarData(pedido.canceladoEm)}</span>` : ""}
      </div>
      <div class="acoes-pedido">
        <button type="button" class="botao claro" data-acao="ver-mapa" data-id="${protegerTexto(pedido.id)}">Ver no mapa</button>
        ${pedido.status === "preparando" ? `<button type="button" class="botao" data-acao="saida" data-id="${protegerTexto(pedido.id)}">Iniciar rota</button>` : ""}
        ${pedido.status === "transito" ? `<button type="button" class="botao verde" data-acao="avancar-rota" data-id="${protegerTexto(pedido.id)}">Avançar GPS (+25%)</button>` : ""}
        ${pedido.status === "transito" ? `<button type="button" class="botao claro" data-acao="entrega" data-id="${protegerTexto(pedido.id)}">Confirmar entrega</button>` : ""}
        ${emAberto ? `<button type="button" class="botao vermelho" data-acao="cancelar" data-id="${protegerTexto(pedido.id)}">Cancelar</button>` : ""}
      </div>
    </article>
  `;
}

function desenharListaPedidos() {
  return dados.pedidos.map(desenharPedido).join("") || "<p>Nenhum pedido cadastrado ainda.</p>";
}

function desenharPedidosERotas() {
  pedidoSelecionado();
  return `
    <h1>Pedidos e Rotas</h1>
    <p class="ajuda">Acompanhe o trajeto da entrega no mapa e atualize o status operacional.</p>
    <section class="painel">
      <h2>Mapa de acompanhamento de rota</h2>
      <p class="aviso" id="info-rota">${TEXTO_PADRAO_ROTA}</p>
      <div id="mapa-rotas" role="region" aria-label="Mapa de rota de entrega"></div>
    </section>
    <section class="painel">
      <h2>Pedidos cadastrados</h2>
      <div class="lista-pedidos" id="lista-pedidos">${desenharListaPedidos()}</div>
    </section>
  `;
}

function atualizarPedidosPagina() {
  const lista = document.querySelector("#lista-pedidos");
  if (lista) lista.innerHTML = desenharListaPedidos();
  atualizarMapa();
}

function textoInfoRota(pedido) {
  const rota = obterRota(pedido.destino);
  let trajeto = "Trajeto em linha reta (simulação).";
  if (rota) {
    const km = rota.distanciaKm.toLocaleString("pt-BR", { maximumFractionDigits: 1 });
    const tempo = rota.duracaoMin !== null ? ` · ≈ ${Math.max(1, Math.round(rota.duracaoMin))} min de carro` : "";
    trajeto = `Trajeto pelas vias (OSRM): ${km} km${tempo}. Posição do veículo simulada.`;
  }
  return `Pedido #${pedido.id} (${pedido.hospital}) · Progresso: ${pedido.progressoRota || 0}% · Motorista: ${pedido.motorista || "Não atribuído"} · ${trajeto}`;
}

function destruirMapa() {
  if (mapaInstancia) {
    try {
      mapaInstancia.remove();
    } catch (erro) {
      // Um problema na biblioteca de mapas nunca pode travar a navegação do sistema
      console.warn("Falha ao remover o mapa:", erro);
    }
    mapaInstancia = null;
    camadaMapa = null;
  }
  pedidoEnquadrado = undefined;
}

function atualizarMapa() {
  try {
    desenharMapa();
  } catch (erro) {
    console.warn("Falha ao desenhar o mapa:", erro);
    const info = document.querySelector("#info-rota");
    if (info) info.textContent = "Não foi possível desenhar o mapa agora. O restante do sistema continua funcionando.";
    destruirMapa();
  }
}

function desenharMapa() {
  if (paginaAtual !== "pedidos") return;
  const container = document.querySelector("#mapa-rotas");
  if (!container) return;

  const info = document.querySelector("#info-rota");
  const pedido = pedidoSelecionado();
  if (pedido) solicitarRota(pedido.destino);
  if (info) info.textContent = pedido ? textoInfoRota(pedido) : TEXTO_PADRAO_ROTA;

  const L = globalThis.L;
  if (!L) {
    if (info) info.textContent = "Mapa externo indisponível (sem conexão com o Leaflet). Modo de coordenadas ativo.";
    container.innerHTML = pedido
      ? `<div class="painel">Origem: (${ORIGEM_FARMACIA.lat}, ${ORIGEM_FARMACIA.lng})<br>Posição atual: (${pedido.posicaoAtual.lat.toFixed(4)}, ${pedido.posicaoAtual.lng.toFixed(4)})<br>Destino: (${pedido.destino.lat.toFixed(4)}, ${pedido.destino.lng.toFixed(4)})</div>`
      : "";
    return;
  }

  if (mapaInstancia && mapaInstancia.getContainer() !== container) destruirMapa();

  if (!mapaInstancia) {
    // zoomAnimation desligado: se o usuário trocar de página durante a animação de zoom, o Leaflet
    // dispara um erro ("_leaflet_pos" de undefined) num temporizador depois que o mapa foi removido.
    mapaInstancia = L.map(container, { zoomAnimation: false }).setView([ORIGEM_FARMACIA.lat, ORIGEM_FARMACIA.lng], 13);
    L.tileLayer("https://tile.openstreetmap.org/{z}/{x}/{y}.png", {
      maxZoom: 19,
      attribution: '&copy; <a href="https://www.openstreetmap.org/copyright">OpenStreetMap</a> contributors',
    }).addTo(mapaInstancia);
    camadaMapa = L.layerGroup().addTo(mapaInstancia);
  }

  camadaMapa.clearLayers();
  L.marker([ORIGEM_FARMACIA.lat, ORIGEM_FARMACIA.lng]).bindPopup("Origem: Base Farmarin").addTo(camadaMapa);

  if (pedido) {
    const rota = obterRota(pedido.destino);
    const posicao = posicaoNoTrajeto(pedido, (pedido.progressoRota || 0) / 100);
    L.marker([posicao.lat, posicao.lng]).bindPopup(`Veículo (${pedido.progressoRota || 0}%)`).addTo(camadaMapa);
    L.marker([pedido.destino.lat, pedido.destino.lng])
      .bindPopup(`Destino: ${protegerTexto(pedido.hospital)}`)
      .addTo(camadaMapa);
    L.polyline(
      rota
        ? rota.pontos
        : [
            [ORIGEM_FARMACIA.lat, ORIGEM_FARMACIA.lng],
            [posicao.lat, posicao.lng],
            [pedido.destino.lat, pedido.destino.lng],
          ],
      { weight: 4 }
    ).addTo(camadaMapa);
  }

  // Enquadra origem + destino só quando o pedido selecionado muda; assim o zoom do usuário é mantido
  const idAtual = pedido ? pedido.id : null;
  if (idAtual !== pedidoEnquadrado) {
    pedidoEnquadrado = idAtual;
    if (pedido) {
      mapaInstancia.fitBounds(
        [
          [ORIGEM_FARMACIA.lat, ORIGEM_FARMACIA.lng],
          [pedido.destino.lat, pedido.destino.lng],
        ],
        { padding: [30, 30], maxZoom: 15, animate: false }
      );
    } else {
      mapaInstancia.setView([ORIGEM_FARMACIA.lat, ORIGEM_FARMACIA.lng], 13);
    }
  }
}

// ----- Estoque -----

function desenharLinhaEstoque(produto) {
  const rotulo = `${produto.nome} ${produto.tamanho}`;
  return `
    <div class="estoque-linha">
      <div>
        <strong>${protegerTexto(produto.nome)}</strong> · ${protegerTexto(produto.tamanho)}<br>
        <small>${formatarMoeda(produto.preco)} · Categoria: ${protegerTexto(produto.categoria)}</small>
      </div>
      <div class="estoque-botoes">
        <span><strong>${produto.estoque} un.</strong></span>
        <button type="button" class="botao claro" data-acao="estoque" data-delta="-1" data-id="${protegerTexto(produto.id)}" aria-label="Diminuir 1 unidade de ${protegerTexto(rotulo)}">−</button>
        <button type="button" class="botao claro" data-acao="estoque" data-delta="1" data-id="${protegerTexto(produto.id)}" aria-label="Aumentar 1 unidade de ${protegerTexto(rotulo)}">+</button>
        <input type="number" class="campo-estoque" id="estoque-valor-${protegerTexto(produto.id)}" min="0" step="1" inputmode="numeric" placeholder="Qtd." aria-label="Novo estoque de ${protegerTexto(rotulo)}">
        <button type="button" class="botao" data-acao="definir-estoque" data-id="${protegerTexto(produto.id)}">Definir</button>
      </div>
    </div>
  `;
}

function desenharEstoque() {
  return `
    <h1>Estoque</h1>
    <p class="ajuda">Ajuste manual de unidades por apresentação. Use + / − para ajustes de 1 unidade ou digite a quantidade total e clique em "Definir" (ex.: após uma contagem ou entrada de mercadoria).</p>
    <section class="painel" id="lista-estoque">${dados.produtos.map(desenharLinhaEstoque).join("")}</section>
  `;
}

function atualizarListaEstoque() {
  const lista = document.querySelector("#lista-estoque");
  if (lista) lista.innerHTML = dados.produtos.map(desenharLinhaEstoque).join("");
}

// ---------------------------------------------------------------------
// 8. Navegação e renderização
// ---------------------------------------------------------------------

function paginaDoHash() {
  const nome = String(location.hash || "").replace(/^#\/?/, "");
  return PAGINAS.includes(nome) ? nome : "inicio";
}

function mostrarPagina() {
  destruirMapa();

  if (paginaAtual === "catalogo") areaPrincipal.innerHTML = desenharCatalogo();
  else if (paginaAtual === "carrinho") areaPrincipal.innerHTML = desenharCarrinho();
  else if (paginaAtual === "pedidos") areaPrincipal.innerHTML = desenharPedidosERotas();
  else if (paginaAtual === "estoque") areaPrincipal.innerHTML = desenharEstoque();
  else areaPrincipal.innerHTML = desenharResumo();

  document.querySelectorAll("[data-pagina]").forEach((botao) => {
    const ativo = botao.dataset.pagina === paginaAtual;
    botao.classList.toggle("ativo", ativo);
    if (ativo) botao.setAttribute("aria-current", "page");
    else botao.removeAttribute("aria-current");
  });

  document.title = `${TITULOS_PAGINAS[paginaAtual]} · Farmarin Humanova`;
  atualizarContadorCarrinho();
  atualizarMapa();
}

function irParaPagina(pagina) {
  paginaAtual = PAGINAS.includes(pagina) ? pagina : "inicio";
  const alvo = `#/${paginaAtual}`;
  if (location.hash !== alvo) location.hash = alvo;
  mostrarPagina();
}

// Guarda qual botão/campo tinha o foco para devolvê-lo depois de redesenhar (acessibilidade por teclado)
function capturarFoco() {
  const ativo = document.activeElement;
  if (!ativo || ativo === document.body || !areaPrincipal.contains(ativo)) return null;
  const { acao, id, delta } = ativo.dataset;
  if (acao) {
    let seletor = `[data-acao="${escaparSeletor(acao)}"]`;
    if (id) seletor += `[data-id="${escaparSeletor(id)}"]`;
    if (delta) seletor += `[data-delta="${escaparSeletor(delta)}"]`;
    return seletor;
  }
  if (ativo.id) return `[id="${escaparSeletor(ativo.id)}"]`;
  return null;
}

function restaurarFoco(seletor) {
  if (!seletor) return;
  const alvo = areaPrincipal.querySelector(seletor);
  if (alvo && !alvo.disabled) {
    alvo.focus();
    return;
  }
  const titulo = areaPrincipal.querySelector("h1");
  if (titulo) {
    titulo.setAttribute("tabindex", "-1");
    titulo.focus();
  }
}

// Atualiza só o que mudou na página atual (sem recriar campos de digitação)
function atualizarPaginaAtual() {
  const foco = capturarFoco();
  if (paginaAtual === "catalogo") atualizarGradeCatalogo();
  else if (paginaAtual === "carrinho") atualizarPainelCarrinho();
  else if (paginaAtual === "pedidos") atualizarPedidosPagina();
  else if (paginaAtual === "estoque") atualizarListaEstoque();
  else mostrarPagina();
  atualizarContadorCarrinho();
  restaurarFoco(foco);
}

// ---------------------------------------------------------------------
// 9. Eventos
// ---------------------------------------------------------------------

document.addEventListener("input", (evento) => {
  const alvo = evento.target;
  if (!(alvo instanceof Element)) return;

  if (alvo.id === "campo-busca") {
    filtroBusca = alvo.value;
    atualizarGradeCatalogo();
    return;
  }

  const formulario = alvo.form;
  if (formulario && formulario.id === "formulario-checkout" && alvo.name in rascunho) {
    rascunho[alvo.name] = alvo.value;
    if (["endereco", "cidade", "coordenadas"].includes(alvo.name)) {
      erroGeo = "";
      pintarGeo();
    }
  }
});

document.addEventListener("change", (evento) => {
  if (evento.target.id === "filtro-categoria") {
    filtroCategoria = evento.target.value;
    atualizarGradeCatalogo();
  }
});

document.addEventListener("keydown", (evento) => {
  const alvo = evento.target;
  if (evento.key === "Enter" && alvo instanceof Element && alvo.id.startsWith("estoque-valor-")) {
    evento.preventDefault();
    const id = alvo.id.slice("estoque-valor-".length);
    const botao = document.querySelector(`[data-acao="definir-estoque"][data-id="${escaparSeletor(id)}"]`);
    if (botao) botao.click();
  }
});

function executarAcao(acao, id, botao) {
  // Outra aba pode ter mudado os dados: relê antes de alterar
  sincronizarDados();

  if (acao === "localizar-endereco") {
    localizarEndereco();
    return;
  }

  if (acao === "add-carrinho") {
    const res = adicionarAoCarrinho(id, 1);
    mostrarAviso(res.msg, res.ok ? "ok" : "erro");
    atualizarPaginaAtual();
    return;
  }

  if (acao === "qtd-carrinho") {
    const res = alterarQuantidadeCarrinho(id, Number(botao.dataset.delta));
    if (!res.ok && res.msg) mostrarAviso(res.msg, "erro");
    atualizarPaginaAtual();
    return;
  }

  if (acao === "remover-carrinho") {
    removerDoCarrinho(id);
    atualizarPaginaAtual();
    return;
  }

  if (acao === "estoque" || acao === "definir-estoque") {
    const produto = encontrarProduto(id);
    if (!produto) return;
    if (bloquearSemServidor()) return;

    if (acao === "estoque") {
      const novoEstoque = produto.estoque + Number(botao.dataset.delta);
      if (novoEstoque < 0) {
        mostrarAviso("O estoque não pode ficar negativo.", "erro");
        return;
      }
      if (modoApi) {
        operarServidor(() => chamarApi("/estoque/definir", { metodo: "POST", corpo: { sku: id, quantidade: novoEstoque } }));
        return;
      }
      produto.estoque = novoEstoque;
    } else {
      const campo = document.querySelector(`[id="estoque-valor-${escaparSeletor(id)}"]`);
      const texto = campo ? campo.value.trim() : "";
      const numero = Number(texto);
      if (texto === "" || !Number.isInteger(numero) || numero < 0 || numero > 1000000) {
        mostrarAviso("Informe uma quantidade inteira, de 0 a 1.000.000.", "erro");
        return;
      }
      if (modoApi) {
        operarServidor(() => chamarApi("/estoque/definir", { metodo: "POST", corpo: { sku: id, quantidade: numero } }));
        return;
      }
      produto.estoque = numero;
    }
    salvarDados();
    atualizarPaginaAtual();
    return;
  }

  const pedido = dados.pedidos.find((item) => item.id === id);
  if (!pedido) return;

  if (acao === "ver-mapa") {
    pedidoSelecionadoId = pedido.id;
    if (paginaAtual === "pedidos") atualizarPaginaAtual();
    else irParaPagina("pedidos");
    const mapa = document.querySelector("#mapa-rotas");
    if (mapa && typeof mapa.scrollIntoView === "function") mapa.scrollIntoView({ behavior: "smooth", block: "center" });
    return;
  }

  if (modoApi || apiPresente) {
    executarAcaoPedidoServidor(acao, pedido);
    return;
  }

  if (acao === "saida") {
    if (pedido.status !== "preparando") return;
    iniciarRota(pedido);
    pedidoSelecionadoId = pedido.id;
  } else if (acao === "avancar-rota") {
    pedidoSelecionadoId = pedido.id;
    avancarProgressoRota(pedido);
  } else if (acao === "entrega") {
    if (pedido.status !== "transito") return;
    if (!confirmarAcao(`Confirmar que o pedido #${pedido.id} (${pedido.hospital}) foi entregue?`)) return;
    confirmarEntrega(pedido);
    pedidoSelecionadoId = pedido.id;
  } else if (acao === "cancelar") {
    const aviso =
      pedido.status === "transito"
        ? `O pedido #${pedido.id} já saiu para entrega. Cancelar devolve os itens ao estoque e não pode ser desfeito. Continuar?`
        : `Cancelar o pedido #${pedido.id} (${pedido.hospital})? Os itens voltam ao estoque e a ação não pode ser desfeita.`;
    if (!confirmarAcao(aviso)) return;
    cancelarPedido(pedido.id);
  } else {
    return;
  }

  salvarDados();
  atualizarPaginaAtual();
}

function executarAcaoPedidoServidor(acao, pedido) {
  if (bloquearSemServidor()) return;
  const rota = `/pedidos/${encodeURIComponent(pedido.id)}`;
  const mudarStatus = (status, motivo) =>
    operarServidor(() => chamarApi(`${rota}/status`, { metodo: "POST", corpo: { status, motivo } }));

  if (acao === "saida") {
    if (pedido.status !== "preparando") return;
    pedidoSelecionadoId = pedido.id;
    mudarStatus("transito");
  } else if (acao === "avancar-rota") {
    if (pedido.status !== "transito") return;
    pedidoSelecionadoId = pedido.id;
    const novo = Math.min(100, (pedido.progressoRota || 0) + 25);
    operarServidor(() => chamarApi(`${rota}/progresso`, { metodo: "POST", corpo: { progresso: novo } }));
  } else if (acao === "entrega") {
    if (pedido.status !== "transito") return;
    if (!confirmarAcao(`Confirmar que o pedido #${pedido.id} (${pedido.hospital}) foi entregue?`)) return;
    pedidoSelecionadoId = pedido.id;
    mudarStatus("entregue");
  } else if (acao === "cancelar") {
    const aviso =
      pedido.status === "transito"
        ? `O pedido #${pedido.id} já saiu para entrega. Cancelar devolve os itens aos lotes de origem e não pode ser desfeito. Continuar?`
        : `Cancelar o pedido #${pedido.id} (${pedido.hospital})? Os itens voltam aos lotes de origem e a ação não pode ser desfeita.`;
    if (!confirmarAcao(aviso)) return;
    mudarStatus("cancelado", "Cancelado pelo operador");
  }
}

document.addEventListener("click", (evento) => {
  if (!(evento.target instanceof Element)) return;

  const botaoPagina = evento.target.closest("[data-pagina]");
  if (botaoPagina) {
    irParaPagina(botaoPagina.dataset.pagina);
    return;
  }

  const botaoAcao = evento.target.closest("[data-acao]");
  if (!botaoAcao || botaoAcao.disabled) return;
  executarAcao(botaoAcao.dataset.acao, botaoAcao.dataset.id, botaoAcao);
});

document.addEventListener("submit", async (evento) => {
  if (evento.target.id !== "formulario-checkout") return;
  evento.preventDefault();

  sincronizarDados();

  const mensagemErro = document.querySelector("#mensagem-erro");
  const falhar = (mensagem) => {
    const alvoErro = document.querySelector("#mensagem-erro") || mensagemErro;
    if (alvoErro) alvoErro.textContent = mensagem;
  };
  falhar("");

  // 1) Valida TUDO antes de alterar qualquer dado
  if (dados.carrinho.length === 0) return falhar("Adicione pelo menos um item ao carrinho.");

  const resumo = calcularCarrinho();
  if (resumo.linhas.length !== dados.carrinho.length) {
    return falhar("Há itens no carrinho que não estão mais disponíveis. Revise o carrinho.");
  }
  for (const { item, produto } of resumo.linhas) {
    if (item.quantidade > produto.estoque) {
      return falhar(`Estoque insuficiente para ${produto.nome} (${produto.tamanho}): disponível ${produto.estoque} un.`);
    }
  }

  const valores = lerValoresFormulario(evento.target);
  Object.assign(rascunho, valores);

  if (!valores.hospital || !valores.endereco || !valores.cidade) {
    return falhar("Preencha hospital/cliente, endereço e cidade.");
  }

  const previsaoMs = Date.parse(valores.previsao);
  if (!Number.isFinite(previsaoMs)) return falhar("Informe uma data e hora de previsão de entrega válidas.");
  if (previsaoMs < Date.now() - 60000) return falhar("A previsão de entrega não pode estar no passado.");

  if (!localizacaoConfere(valores)) {
    return falhar('Clique em "Localizar endereço no mapa" e confira o local antes de confirmar o pedido.');
  }

  if (bloquearSemServidor()) return falhar("Servidor/banco indisponível. O pedido não foi salvo.");

  if (modoApi) {
    // O servidor confere o estoque por lote, define preço/total e grava tudo numa única transação.
    const enderecoCompleto = `${valores.endereco}, ${valores.cidade}`;
    const corpo = {
      itens: resumo.linhas.map(({ item, produto }) => ({ sku: produto.id, quantidade: item.quantidade })),
      cliente: { tipo: "PJ", nome: valores.hospital, endereco: enderecoCompleto },
      endereco: enderecoCompleto,
      lat: localizacao.lat,
      lng: localizacao.lng,
      previsao_entrega: valores.previsao,
      motorista: valores.motorista || null,
    };

    const botaoEnviar = evento.target.querySelector('[type="submit"]');
    if (botaoEnviar) botaoEnviar.disabled = true;

    // distancia_km = distância por rua (OSRM). Se a rota não ficar pronta, usa a linha reta como reserva.
    const rotaPedido = await aguardarRota({ lat: localizacao.lat, lng: localizacao.lng });
    const kmParaGravar = rotaPedido ? rotaPedido.distanciaKm : localizacao.distanciaKm;
    if (numeroFinito(kmParaGravar)) corpo.distancia_km = Math.round(kmParaGravar * 100) / 100;
    let criado = null;
    let motivoFalha = "";
    const deuCerto = await operarServidor(async () => {
      try {
        criado = await chamarApi("/pedidos", { metodo: "POST", corpo });
      } catch (erro) {
        motivoFalha = erro.message;
        throw erro;
      }
    });
    if (!deuCerto || !criado) {
      const botaoAtual = document.querySelector('#formulario-checkout [type="submit"]');
      if (botaoAtual) botaoAtual.disabled = false;
      if (motivoFalha) falhar(motivoFalha);
      return;
    }
    dados.carrinho = [];
    pedidoSelecionadoId = criado.codigo;
    rascunho = rascunhoVazio();
    localizacao = null;
    erroGeo = "";
    salvarDados();
    mostrarAviso(`Pedido #${criado.codigo} criado com sucesso.`, "ok");
    irParaPagina("pedidos");
    return;
  }


  // 2) Monta o pedido completo (sem tocar no estoque)
  const itensPedido = resumo.linhas.map(({ item, produto }) => ({
    produtoId: produto.id,
    nome: produto.nome,
    tamanho: produto.tamanho,
    quantidade: item.quantidade,
    precoUnitario: produto.preco,
  }));

  const novoPedido = {
    id: gerarIdPedido(),
    hospital: valores.hospital,
    endereco: valores.endereco,
    cidade: valores.cidade,
    motorista: valores.motorista,
    itens: itensPedido,
    subtotal: resumo.subtotalCentavos / 100,
    frete: resumo.freteCentavos / 100,
    total: resumo.totalCentavos / 100,
    status: "preparando",
    progressoRota: 0,
    origem: { lat: ORIGEM_FARMACIA.lat, lng: ORIGEM_FARMACIA.lng },
    posicaoAtual: { lat: ORIGEM_FARMACIA.lat, lng: ORIGEM_FARMACIA.lng },
    destino: { lat: localizacao.lat, lng: localizacao.lng },
    enderecoMapa: localizacao.rotulo,
    criadoEm: new Date().toISOString(),
    previsao: new Date(previsaoMs).toISOString(),
    saiuEm: "",
    entregueEm: "",
  };

  // 3) Só agora aplica tudo de uma vez
  for (const { item, produto } of resumo.linhas) produto.estoque -= item.quantidade;
  dados.pedidos.unshift(novoPedido);
  dados.carrinho = [];
  pedidoSelecionadoId = novoPedido.id;
  rascunho = rascunhoVazio();
  localizacao = null;
  erroGeo = "";
  salvarDados();

  mostrarAviso(`Pedido #${novoPedido.id} criado com sucesso.`, "ok");
  irParaPagina("pedidos");
});

window.addEventListener("hashchange", () => {
  const pagina = paginaDoHash();
  if (pagina !== paginaAtual) {
    paginaAtual = pagina;
    mostrarPagina();
  }
});

// Outra aba/janela alterou os dados
window.addEventListener("storage", (evento) => {
  if (evento.key !== null && evento.key !== (modoApi ? CHAVE_CARRINHO_API : CHAVE_SALVAMENTO)) return;
  if (modoApi) dados.carrinho = lerCarrinhoApi();
  else dados = lerDados();
  atualizarContadorCarrinho();
  const ativo = document.activeElement;
  const digitando = ativo && ativo !== document.body && areaPrincipal.contains(ativo) &&
    (ativo.tagName === "INPUT" || ativo.tagName === "SELECT");
  if (digitando && paginaAtual !== "catalogo" && paginaAtual !== "carrinho") {
    mostrarAviso("Os dados foram atualizados em outra aba. Troque de página para ver as mudanças.");
    return;
  }
  atualizarPaginaAtual();
});

// Ao voltar para a aba, atualiza estoque/pedidos que outra pessoa possa ter alterado
document.addEventListener("visibilitychange", async () => {
  if (document.visibilityState !== "visible" || !modoApi || operacaoEmAndamento) return;
  const ativo = document.activeElement;
  if (ativo && ativo !== document.body && areaPrincipal.contains(ativo) && ativo.tagName === "INPUT") return;
  try {
    await carregarDoServidor();
    atualizarPaginaAtual();
  } catch {
    /* sem rede agora: mantém o que está na tela */
  }
});

if (podeUsarServidor()) {
  areaPrincipal.textContent = "Conectando ao servidor…";
  iniciarModoApi().finally(mostrarPagina);
} else {
  mostrarPagina();
}
