"use strict";
const $ = (id) => document.getElementById(id);
const DB = JSON.parse($("data").textContent);
const glyphs = {
  compare: '<path d="M4 5h16M4 12h10M4 19h5"/>',
  circuit:
    '<path d="M3 6h18M3 18h18M9 6v12"/><circle cx="9" cy="6" r="2" fill="currentColor"/><circle cx="9" cy="18" r="3.7" fill="white"/><path d="M9 15v6M6 18h6"/>',
  limits: '<path d="M4 19v-6M10 19V5M16 19V9M22 19V3"/>',
  review:
    '<rect x="5" y="4" width="14" height="17" rx="2"/><path d="M9 4V2h6v2M8 13l3 3 5-6"/>',
  save: '<path d="M12 3v12m-4-4 4 4 4-4M4 15v4q0 2 2 2h12q2 0 2-2v-4"/>',
  next: '<path d="m9 5 7 7-7 7"/>',
  external: '<path d="M8 5h11v11M19 5 5 19"/>',
};
function icon(name, size = 17) {
  return (
    '<svg width="' +
    size +
    '" height="' +
    size +
    '" viewBox="0 0 24 24" aria-hidden="true" stroke="currentColor" fill="none" stroke-linejoin="round" stroke-linecap="round" stroke-width="1.8">' +
    glyphs[name] +
    "</svg>"
  );
}
for (const i of document.querySelectorAll("i[data-icon]"))
  i.innerHTML = icon(i.dataset.icon, 15);
const views = [
  ["compare", "Held-out tests", "Compare"],
  ["circuit", "25-bit circuits", "25-bit"],
  ["limits", "Workspace limits", "Space"],
  ["review", "Verification", "Checks"],
];
const names = {
  released: "Released fallback",
  selectswap: "SelectSwap",
  qualtran: "Qualtran",
  template: "Tuned template",
  joint: "Joint search",
  baseline: "Literal export",
  optimized: "Rewritten export",
  fixed: "Fixed controls",
  split: "Split intercept",
  residual: "Full residual",
  "fold-split": "Folded split",
  "fold-residual": "Folded residual",
  "recoded-split": "Recoded split",
  unitary: "Unitary",
};
const metrics = {
  t: "T gates",
  gates: "Operations",
  logical_qubits: "Logical qubits",
  depth: "Depth",
  t_depth: "T-depth",
  measurements: "Measurements",
  feedforward: "Feedforward",
  tq: "T × qubits",
};
const state = {
  page: "compare",
  func: "asin",
  width: "8",
  model: "adaptive",
  metric: "t",
  selected: "joint",
  report: "primary",
  period: "16",
  focus: "layout",
  table: false,
};
const esc = (s) =>
  String(s).replace(
    /[&<>"']/g,
    (c) =>
      ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[
        c
      ],
  );
const num = (n) =>
  Number.isFinite(n)
    ? n.toLocaleString("en-US", { maximumFractionDigits: 3 })
    : "—";
const bound = (r) => {
  if (!r) return "—";
  const [a, b = "1"] = r.split("/"),
    v = Number(a) / Number(b);
  return v < 0.001
    ? v.toExponential(5).replace("e-", "e−")
    : String(+v.toPrecision(6));
};
const label = (r) => r.label || names[r.method] || r.method;
const score = (r, k = state.metric) =>
  r.cost ? (k === "tq" ? r.cost.t * r.cost.logical_qubits : r.cost[k]) : null;
const primary = DB.held.rows.filter((r) => !r.case.startsWith("stress"));
const stress = DB.held.rows.filter((r) => r.case.startsWith("stress"));
const stressName = {
  "stress-asin": "Tight arcsin",
  "stress-atan": "One-wire arctan",
};
function controls(id, title, opts, chosen) {
  const s =
    '<select id="' +
    id +
    '" aria-label="' +
    esc(title) +
    '">' +
    Object.entries(opts)
      .map(
        ([i, n]) =>
          '<option value="' +
          esc(i) +
          '" ' +
          (i === chosen ? "selected" : "") +
          ">" +
          esc(n) +
          "</option>",
      )
      .join("") +
    "</select>";
  return id === "metric"
    ? s
    : '<label class="filter"><span>' + esc(title) + "</span>" + s + "</label>";
}
function tabs(key, values, active) {
  return (
    '<div class="tabs">' +
    Object.entries(values)
      .map(
        ([k, name]) =>
          "<button data-" +
          key +
          '="' +
          k +
          '" aria-pressed="' +
          (k === active) +
          '">' +
          name +
          "</button>",
      )
      .join("") +
    "</div>"
  );
}
function kpi(title, val, sub) {
  return (
    '<dl class="kpi"><dt>' +
    esc(title) +
    "</dt><dd>" +
    esc(val) +
    "</dd><small>" +
    esc(sub) +
    "</small></dl>"
  );
}
function panelHead(name, desc, extra = "") {
  return (
    '<div class="panel-heading"><div><h2>' +
    esc(name) +
    "</h2>" +
    (desc ? "<p>" + esc(desc) + "</p>" : "") +
    "</div>" +
    extra +
    "</div>"
  );
}
function title(name, context, tag) {
  $("headline").innerHTML =
    '<div class="title-line"><h1>' +
    esc(name) +
    '</h1><span class="chip">' +
    esc(tag) +
    "</span></div><p>" +
    esc(context) +
    "</p>";
}
const mode = () =>
  state.page === "compare"
    ? state.func + "-" + state.width + "-" + state.model
    : state.page;
function comparison() {
  if (state.page === "compare" && state.model === "fixed")
    return DB.matched.rows.filter(
      (r) => r.case === state.func + "-" + state.width + "-adaptive",
    );
  if (state.page === "compare")
    return DB.held.rows.filter((r) => r.case === mode());
  if (state.page === "limits")
    return DB.wide.rows
      .filter((r) => r.case.startsWith("workspace-"))
      .map((r) => ({
        ...r,
        method: r.case,
        label: r.spec.workspace + " clean wires",
      }));
  if (state.func === "asin") {
    const x = {
      baseline: DB.ablation.literal,
      fixed: DB.ablation["affine+parity"],
      optimized: DB.ablation["affine+parity+correction"],
    };
    return ["baseline", "fixed", "optimized"].map((m) => ({
      case: "asin-25-adaptive",
      method: m,
      cost: x[m],
      qasm_sha256: x[m].qasm_sha256,
      circuit_sha256: DB.release.translations.ops_sha256,
      status: "checked",
      error_bound: "1/8000000",
      spec_sha256: DB.asinSpec,
      spec: DB.asin,
      attempts: 1,
    }));
  }
  if (state.focus === "control")
    return DB.wide.rows
      .filter((r) => ["joint", "unitary"].includes(r.case))
      .map((r) => ({
        ...r,
        method: r.case,
        label: r.case === "joint" ? "Adaptive" : "Unitary",
      }));
  return DB.wide.rows
    .filter((r) => !r.case.startsWith("workspace-") && r.case !== "unitary")
    .map((r) => ({ ...r, method: r.case }));
}
function summary(rows) {
  const checked = rows.filter((r) => r.cost);
  const q = checked.reduce((best, r) =>
    r.cost.logical_qubits < best.cost.logical_qubits ? r : best,
  );
  const low = checked[0],
    best = score(low),
    worst = score(checked.at(-1)),
    gap = worst - best;
  const diff = worst ? ((100 * gap) / worst).toFixed(1) + "%" : "0%";
  const ties = checked.filter((r) => score(r) === best).length;
  return (
    '<div class="kpis">' +
    [
      kpi(
        "Minimum · " + metrics[state.metric],
        num(best),
        ties > 1 ? ties + " tied" : label(low),
      ),
      kpi(
        "Fewest qubits",
        num(q.cost.logical_qubits),
        checked.every((r) => r.cost.logical_qubits === q.cost.logical_qubits)
          ? "Same width throughout"
          : label(q),
      ),
      kpi("Range", num(gap), diff + " of largest value"),
      kpi(
        "Verified",
        checked.length + " / " + rows.length,
        state.page === "limits"
          ? "Workspace budgets"
          : state.page === "circuit"
            ? "Circuit exports"
            : "Search methods",
      ),
    ].join("") +
    "</div>"
  );
}
function bars(rows) {
  const max = Math.max(1, ...rows.map((r) => score(r) || 0));
  const body = rows
    .map((r) => {
      const active = state.selected === r.method,
        v = score(r);
      return (
        '<button data-row="' +
        esc(r.method) +
        '" class="bar ' +
        (active ? "active" : "") +
        '" aria-pressed="' +
        active +
        '"><span class="bar-name">' +
        esc(label(r)) +
        (active ? '<span class="chip accent">Selected</span>' : "") +
        '</span><span class="bar-track">' +
        (v === null
          ? '<span class="bar-detail">Search exhausted</span>'
          : '<span class="ink" style="width:' +
            ((100 * v) / max).toFixed(4) +
            '%"></span><span class="num">' +
            num(v) +
            "</span>") +
        "</span></button>"
      );
    })
    .join("");
  return (
    '<section class="panel">' +
    panelHead(
      "Resource comparison",
      "Lower values rank first.",
      controls("metric", "Compare resource", metrics, state.metric),
    ) +
    '<div class="bars">' +
    body +
    "</div></section>"
  );
}
function grid(rows) {
  let rank = 0,
    prev = NaN;
  const body = rows
    .map((r, i) => {
      const v = score(r);
      if (v !== prev) rank = i + 1;
      prev = v;
      const active = state.selected === r.method;
      return (
        '<button class="' +
        (active ? "active" : "") +
        '" data-row="' +
        esc(r.method) +
        '" aria-pressed="' +
        active +
        '"><span class="method"><em>' +
        (v === null ? "–" : rank) +
        '</em><span class="dot"></span>' +
        esc(label(r)) +
        "</span>" +
        ["logical_qubits", "gates", "depth"]
          .map((k) => "<span>" + num(score(r, k)) + "</span>")
          .join("") +
        "</button>"
      );
    })
    .join("");
  return (
    '<section class="panel">' +
    panelHead("Circuit resources", "Select a row to inspect its certificate.") +
    '<div class="rank"><div class="rank-head"><span>Method</span><span>Qubits</span><span>Operations</span><span>Depth</span></div>' +
    body +
    "</div></section>"
  );
}
function matrix(columns, rows) {
  return (
    '<div class="scroll" tabindex="0" role="region" aria-label="Scrollable resource table"><table><thead><tr>' +
    columns.map((x) => '<th scope="col">' + esc(x) + "</th>").join("") +
    "</tr></thead><tbody>" +
    rows.join("") +
    "</tbody></table></div>"
  );
}
function fullTable(rows) {
  const body = rows.map(
    (r) =>
      '<tr class="' +
      (state.selected === r.method ? "active" : "") +
      '"><td><button data-row="' +
      esc(r.method) +
      '">' +
      esc(label(r)) +
      "</button></td>" +
      Object.keys(metrics)
        .map((k) => "<td>" + num(score(r, k)) + "</td>")
        .join("") +
      "</tr>",
  );
  return (
    '<section class="panel matrix">' +
    panelHead(
      "All resources",
      "One conditional instruction counts as one operation.",
      controls("metric", "Sort by resource", metrics, state.metric),
    ) +
    matrix(["Method", ...Object.values(metrics)], body) +
    "</section>"
  );
}
function facts(name, value, extra = "") {
  return (
    "<dl><dt>" +
    esc(name) +
    "</dt><dd>" +
    esc(value) +
    (extra ? '<span class="detail">' + esc(extra) + "</span>" : "") +
    "</dd></dl>"
  );
}
function inspector(r) {
  let h =
    '<section class="panel evidence">' +
    panelHead(
      label(r),
      r.cost ? "Checked circuit" : "No accepted circuit",
      '<span class="stamp">' +
        (r.attempts ?? 1) +
        " proposal" +
        (r.attempts === 1 ? "" : "s") +
        "</span>",
    );
  if (!r.cost)
    return (
      h +
      '<p class="note">' +
      esc(r.reason || "No candidate met all constraints within budget.") +
      "</p></section>"
    );
  const rs = r.cost,
    s = r.spec || DB.held.specs[r.case];
  const counts = Object.entries(rs.counts).sort(([a], [b]) =>
    a.localeCompare(b),
  );
  h +=
    '<div class="facts">' +
    facts("T + T†", num(rs.t), "T-depth " + num(rs.t_depth)) +
    facts(
      "Measurements",
      num(rs.measurements),
      num(rs.feedforward) + " dependent operations",
    ) +
    facts(
      "Error bound",
      bound(r.error_bound) + " rad",
      "Tolerance " + s.tolerance,
    ) +
    facts(
      "Workspace",
      num(rs.logical_qubits - 2 * s.bits) + " / " + s.workspace,
      "Clean qubits",
    ) +
    "</div>";
  h +=
    '<details><summary>Gate counts and certificate hashes</summary><div class="resources">' +
    counts.map(([g, c]) => facts(g.replace(/^if_/, "if "), num(c))).join("") +
    "</div>";
  const digests = [
    ["Specification", r.spec_sha256],
    ["Circuit", r.circuit_sha256],
    ["OpenQASM", r.qasm_sha256],
    ["Control sequence", rs.control_sha256],
    ["Trial log", r.trace_sha256],
  ];
  return (
    h +
    '<div class="hashes">' +
    digests
      .filter(([, v]) => v)
      .map(
        ([k, v]) =>
          "<dl><dt>" +
          k +
          " · SHA-256</dt><dd><code>" +
          esc(v) +
          "</code></dd></dl>",
      )
      .join("") +
    '<p class="meta">Exact error bound ' +
    esc(r.error_bound) +
    " rad. Synthesis error is zero in the checked logical model.</p></div></details></section>"
  );
}
function latency() {
  const inputs = DB.latency.rows.filter((r) => r.circuit === state.func + "25");
  const entries = inputs.map((r) => {
    const bound = r.lower_bound_ticks[state.period];
    const title =
      r.circuit === "atan25"
        ? "Recoded arctan"
        : r.variant === "baseline"
          ? "Literal export"
          : "Rewritten export";
    return (
      "<tr><td>" +
      title +
      "</td><td>" +
      num(r.weighted_depth) +
      "</td><td>" +
      num(r.t * Number(state.period)) +
      "</td><td>" +
      num(bound) +
      "</td></tr>"
    );
  });
  return (
    '<section class="panel matrix">' +
    panelHead(
      "Latency sensitivity",
      "Hypothetical lower bounds in microseconds.",
      controls(
        "period",
        "Factory period",
        { 4: "4 µs", 16: "16 µs", 64: "64 µs" },
        state.period,
      ),
    ) +
    matrix(
      ["Adaptive circuit", "Dependencies", "Magic state supply", "Lower bound"],
      entries,
    ) +
    '<p class="assumptions">One empty factory supplies one state per period. Each gate costs 1 µs, a measurement 10 µs and a decision 2 µs. Counts include every correction. This model omits routing, error correction and hardware noise.</p></section>'
  );
}
function slopeTest(rows) {
  if (state.page !== "compare") return "";
  const joint = rows.find((r) => r.method === "joint");
  const regime = state.model === "fixed" ? "fixed" : "primary";
  const row = DB.unitSlope.rows.find(
    (r) => r.case === joint.case && r.regime === regime,
  );
  const match = row.circuit_sha256 === joint.circuit_sha256;
  const text = match
    ? "The selected circuit matches joint search byte for byte."
    : "Depth is " + num(row.cost.depth) + " versus " +
      num(joint.cost.depth) + " with joint search.";
  return (
    '<div class="note" id="slope-test"><strong>Post-hoc slope check.</strong> ' +
    "After seeing the results, we refit the direct template’s 48 settings with slope +1. " +
    "It matched all 18 T counts, including " +
    num(row.cost.t) + " here. " + text + "</div>"
  );
}
function note() {
  if (state.page === "compare" && state.model === "fixed")
    return (
      "Secondary analysis. Each circuit uses exactly " +
      state.width +
      " measurements and " +
      String(Number(state.width) * 2) +
      " dependent gates. After rescoring the frozen proposals, joint search wins three cases and loses three. The six unitary cases also split evenly."
    );
  if (
    state.page === "circuit" &&
    state.func === "atan" &&
    state.focus === "control"
  )
    return "With the same arithmetic layout, each unitary inverse replaces one measurement and two dependent corrections at a cost of four additional T gates. The latency model below only covers the adaptive export.";
  if (state.page === "compare")
    return "Each tunable method has 48 proposals. The released fallback is fixed. Over 12 held-out cases, joint search used fewer T gates than the tuned template in 8, tied in 1 and used more in 3. Total operations break the tie for the template. The resulting score is 8–4.";
  if (state.page === "limits")
    return "Each workspace budget allows up to 168 proposals. Counts include allocated wires even when a stage leaves them idle. A failed search means the tested plans ran out.";
  if (state.func === "asin")
    return "All three variants implement the same 19,705 instructions. Keeping controls fixed saves 5,281 operations with identical measurements and conditional gates. Rewriting the corrections saves another 3,257. The latency model below covers the two distributed exports.";
  return "Compared with the folded residual, recoding lowers the T count by 41.82% with identical increments, workspace and control counts. The unfolded and folded versions differ by one grid unit on 2,463 negative inputs. These are development experiments.";
}
function resourceView() {
  const high = state.page === "circuit",
    limits = state.page === "limits";
  const info = limits
    ? "Arctan · 25 bits · adaptive · tolerance 1/8,000,000"
    : high
      ? "Fixed-point add-oracles at tolerance 1/8,000,000 on [−1, 1]."
      : "Compare five constructions on the same signed grid, tolerance and workspace.";
  title(
    limits ? "Workspace limits" : high ? "25-bit circuits" : "Compare methods",
    info,
    limits
      ? "Q2.23"
      : high
        ? "100 qubits"
        : state.model === "fixed"
          ? "6 control cases"
          : "12 held-out cases",
  );
  const rows = comparison();
  rows.sort((a, b) => (score(a) ?? Infinity) - (score(b) ?? Infinity));
  if (!rows.some((x) => x.method === state.selected))
    state.selected = (
      rows.find((x) => x.method === "joint" || x.method === "optimized") ||
      rows[0]
    ).method;
  const selected = rows.find((x) => x.method === state.selected);
  const s = selected.spec || DB.held.specs[selected.case];
  let choices = limits
    ? ""
    : controls(
        "func",
        "Function",
        { asin: "Arcsin", atan: "Arctan" },
        state.func,
      );
  if (high && state.func === "atan")
    choices += controls(
      "focus",
      "Compare",
      { layout: "Layouts", control: "Gate models" },
      state.focus,
    );
  if (!high && !limits)
    choices +=
      controls(
        "width",
        "Precision",
        { 5: "5 bit", 7: "7 bit", 8: "8 bit" },
        state.width,
      ) +
      controls(
        "model",
        "Model",
        { adaptive: "Adaptive", unitary: "Unitary", fixed: "Fixed controls" },
        state.model,
      );
  const tag = limits
    ? "168 proposals per limit"
    : high
      ? state.func === "atan" && state.focus === "control"
        ? "Q2.23 · two models"
        : "Q2.23 · adaptive"
      : "Tolerance " + s.tolerance + " · " + s.workspace + " clean wires";
  $("controls").innerHTML =
    tabs(
      "format",
      { chart: "Comparison", table: "Resource table" },
      state.table ? "table" : "chart",
    ) +
    '<div class="filters">' +
    choices +
    '<span class="context">' +
    esc(tag) +
    "</span></div>";
  $("results").innerHTML =
    summary(rows) +
    (state.table
      ? fullTable(rows)
      : '<div class="panels">' + bars(rows) + grid(rows) + "</div>") +
    inspector(selected) +
    '<div class="note">' +
    esc(note()) +
    "</div>" +
    slopeTest(rows) +
    (high ? latency() : "");
  $("provenance").textContent =
    high && state.func === "asin"
      ? "Discoveries · a88de8f · logical counts"
      : state.page === "compare"
        ? "Protocol · " + DB.held.seed.slice(0, 8) + " · logical counts"
        : "Segmented arctangent · logical counts";
  return rows;
}
function logView() {
  const rows =
    state.report === "primary"
      ? primary
      : state.report === "controls"
        ? DB.matched.rows
        : stress;
  const successes = rows.filter((r) => r.cost);
  const sum = (f) => rows.reduce((n, r) => n + (f(r) || 0), 0);
  title(
    "Verification log",
    "Replays, rejected certificates and search limits for every benchmark method.",
    "100 rows",
  );
  $("controls").innerHTML = tabs(
    "report",
    {
      primary: "Held-out cases",
      controls: "Fixed controls",
      stress: "Stress tests",
    },
    state.report,
  );
  const kpis = [
    kpi("Verified", successes.length + " / " + rows.length, "Accepted exports"),
    kpi("Proposals", num(sum((r) => r.attempts)), "Including infeasible plans"),
    kpi(
      "Rejected proofs",
      num(sum((r) => r.outcomes.rejected)),
      "Reached the verifier",
    ),
    kpi(
      "Replay CPU",
      num(sum((r) => r.check_cpu_seconds)) + " s",
      "Verified exports only",
    ),
  ];
  const body = rows.map((r) => {
    const desc = r.cost ? "Verified" : "Exhausted";
    const caseTitle = stressName[r.case] || r.case.split("-").join(" · ");
    return (
      "<tr><td>" +
      esc(caseTitle) +
      "</td><td>" +
      esc(label(r)) +
      '</td><td><span class="chip ' +
      (r.cost ? "" : "warning") +
      '">' +
      desc +
      "</span></td>" +
      [
        r.attempts,
        r.outcomes.accuracy || 0,
        r.outcomes.workspace || 0,
        r.outcomes.rejected || 0,
        r.search_cpu_seconds,
        r.check_cpu_seconds,
      ]
        .map((v) => "<td>" + num(v) + "</td>")
        .join("") +
      "</tr>"
    );
  });
  const explain =
    state.report === "primary"
      ? "Only a checked winner enters the comparison. Earlier estimates are candidate scores. CPU seconds exclude the optional library import."
      : state.report === "controls"
        ? "30 rechecked exports. Each method uses exactly one measurement and two dependent gates per bit of word width. Search time here is the cost of reconstructing and rescoring existing proposals."
        : "At five bits no output can meet the arcsin endpoint tolerance of 1/1,000. The checker rejected the released table at code −8. With one clean qubit the two successful arctan methods each used 6,076 T gates.";
  $("results").innerHTML =
    '<div class="kpis">' +
    kpis.join("") +
    '</div><div class="note">' +
    explain +
    '</div><section class="panel matrix">' +
    panelHead(
      "All trials by method",
      "Accuracy and workspace columns count failed proposals.",
    ) +
    matrix(
      [
        "Input",
        "Method",
        "Status",
        "Trials",
        "Accuracy",
        "Space",
        "Rejected",
        "Search CPU (s)",
        "Replay CPU (s)",
      ],
      body,
    ) +
    "</section>";
  $("provenance").textContent =
    "Measured on " +
    DB.held.host.system +
    " · " +
    DB.held.host.machine +
    " · Python " +
    DB.held.host.python;
  return rows;
}
let showing = [];
function draw() {
  $("nav").innerHTML =
    '<span class="group">Experiments</span>' +
    views
      .map(
        ([code, full, brief]) =>
          '<button data-page="' +
          code +
          '" ' +
          (code === state.page ? 'aria-current="page"' : "") +
          ">" +
          icon(code, 19) +
          '<span class="full">' +
          full +
          '</span><span class="short">' +
          brief +
          "</span></button>",
      )
      .join("");
  $("crumb").textContent = views.find((v) => v[0] === state.page)[1];
  showing = state.page === "review" ? logView() : resourceView();
  const params = new URLSearchParams(
    Object.entries(state).map(([k, v]) => [k, String(v)]),
  );
  try {
    history.replaceState(null, "", "#" + params.toString());
  } catch {}
}
function restore() {
  const p = new URLSearchParams(location.hash.slice(1));
  const enums = {
    page: views.map((v) => v[0]),
    func: ["asin", "atan"],
    model: ["unitary", "adaptive", "fixed"],
    focus: ["layout", "control"],
    period: ["4", "16", "64"],
    width: ["5", "7", "8"],
    metric: Object.keys(metrics),
    report: ["primary", "stress", "controls"],
  };
  for (const [k, opts] of Object.entries(enums))
    if (opts.includes(p.get(k))) state[k] = p.get(k);
  if (p.get("table") === "true") state.table = true;
  if (p.has("selected")) state.selected = p.get("selected");
}
function save() {
  const keys = [
    "experiment",
    "case",
    "method",
    "status",
    "function",
    "bits",
    "model",
    "tolerance",
    "workspace",
    ...Object.keys(metrics),
    "attempts",
    "rejections",
    "error_bound",
    "search_cpu_s",
    "check_s",
    "qasm_sha256",
    "circuit_sha256",
  ];
  const quote = (x) => '"' + String(x ?? "").replace(/"/g, '""') + '"';
  const lines = showing.map((r) => {
    const s = r.spec || DB.held.specs[r.case];
    return [
      state.page === "review" ? state.report : mode(),
      r.case,
      label(r),
      r.status,
      s.function,
      s.bits,
      s.model,
      s.tolerance,
      s.workspace,
      ...Object.keys(metrics).map((k) => score(r, k)),
      r.attempts,
      r.outcomes?.rejected || 0,
      r.error_bound,
      r.search_cpu_seconds,
      r.check_seconds,
      r.qasm_sha256,
      r.circuit_sha256,
    ]
      .map(quote)
      .join(",");
  });
  const url = URL.createObjectURL(
    new Blob([[keys.join(","), ...lines].join("\r\n") + "\r\n"], {
      type: "text/csv;charset=utf-8",
    }),
  );
  const link = document.createElement("a");
  link.href = url;
  link.download = "qforge-" + mode() + ".csv";
  link.click();
  setTimeout(() => URL.revokeObjectURL(url), 5000);
}
$("csv").addEventListener("click", save);
document.addEventListener("change", (e) => {
  if (
    !["func", "width", "model", "metric", "period", "focus"].includes(
      e.target.id,
    )
  )
    return;
  state[e.target.id] = e.target.value;
  if (e.target.id === "func" && state.page === "circuit")
    state.metric = state.func === "asin" ? "gates" : "t";
  if (e.target.id === "func")
    state.selected =
      state.page === "circuit" && state.func === "asin" ? "optimized" : "joint";
  draw();
  $(e.target.id).focus({ preventScroll: true });
});
document.addEventListener("click", (e) => {
  const btn = e.target.closest(
    "button[data-page],button[data-format],button[data-report],button[data-row]",
  );
  if (!btn) return;
  const data = btn.dataset,
    parent = btn.parentElement.className;
  if (data.page) {
    state.focus = "layout";
    state.page = data.page;
    state.selected = state.page === "limits" ? "workspace-50" : "joint";
    state.table = false;
    state.metric =
      state.page === "circuit" && state.func === "asin" ? "gates" : "t";
  } else if (data.row) state.selected = data.row;
  else if (data.report) state.report = data.report;
  else if (data.format) state.table = data.format === "table";
  draw();
  if (data.page) {
    window.scrollTo(0, 0);
    $("main").focus({ preventScroll: true });
  } else {
    const [k, v] = Object.entries(data)[0],
      prefix = parent === "rank" || parent === "bars" ? "." + parent + " " : "";
    document
      .querySelector(prefix + "button[data-" + k + '="' + CSS.escape(v) + '"]')
      ?.focus({ preventScroll: true });
  }
});
restore();
draw();
