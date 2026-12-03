// Enhance the server-rendered bibliography. All records and detail links remain usable without JS.
const explorer = document.querySelector("[data-paper-explorer]");
if (explorer) initialize(explorer);

// Draw each displayed reference across the gap between its two labeled nodes.
function connectColumns(grid, left, center, right) {
  const ns = "http://www.w3.org/2000/svg";
  const svg = document.createElementNS(ns, "svg");
  svg.classList.add("paper-wires");
  svg.setAttribute("aria-hidden", "true");
  grid.prepend(svg);
  function redraw() {
    if (!grid.isConnected || !svg.clientWidth) return;
    svg.replaceChildren();
    const frame = grid.getBoundingClientRect();
    function connect(from, to) {
      const a = from.getBoundingClientRect(), b = to.getBoundingClientRect();
      const x = a.right-frame.left, y = a.top+a.height/2-frame.top;
      const endX = b.left-frame.left, endY = b.top+b.height/2-frame.top;
      const middle = (x+endX)/2;
      const path = document.createElementNS(ns, "path");
      path.setAttribute("d", `M ${x} ${y} C ${middle} ${y}, ${middle} ${endY}, ${endX} ${endY} m -5 -3 l 5 3 -5 3`);
      svg.append(path);
    }
    left.querySelectorAll("button").forEach(node => connect(node, center));
    right.querySelectorAll("button").forEach(node => connect(center, node));
  }
  const observer = new ResizeObserver(redraw);
  observer.observe(grid);
  redraw();
  return observer;
}

async function initialize(root) {
  const byId = id => document.getElementById(id);
  const ui = JSON.parse(root.dataset.ui);
  const format = (template, values) => template.replace(/\{(\w+)\}/g, (_, key) => String(values[key]));
  const normal = value => value.normalize("NFKD").replace(/\p{M}/gu, "").toLowerCase();
  const list = byId("bib-explorer-list");
  const query = byId("explorer-search"), chapter = byId("chapter-filter");
  const collection = byId("paper-collection"), concept = byId("paper-concept");
  const from = byId("paper-from"), to = byId("paper-to"), sort = byId("paper-sort");
  const onlyLinked = byId("formalized-only");
  const controls = root.querySelector(".paper-controls");
  const pageSize = 12;
  const records = [...list.querySelectorAll(".bib-card")].map(card => ({
    card, id: card.id, title: card.querySelector(".bib-title").textContent,
    year: /^\d{4}$/.test(card.dataset.year) ? Number(card.dataset.year) : null,
    text: normal(card.dataset.search), edges: {}
  }));
  const byKey = new Map(records.map(record => [record.id, record]));
  let index = null, page = 0, focused = "", selected = "", matching = [];
  let paperFocus = "";
  let wires;
  const collator = new Intl.Collator(document.documentElement.lang, {numeric: true});
  const elem = (tag, value) => {
    const el = document.createElement(tag);
    if (value !== undefined) el.textContent = value;
    return el;
  };
  function button(label, action) {
    const el = elem("button", label);
    el.type = "button";
    el.addEventListener("click", action);
    return el;
  }
  function showEvidence(edge, owner, target) {
    const box = byId("paper-evidence");
    const caption = elem("strong", ui.evidence + " · " + owner + " → " + target);
    const links = elem("div"); links.className = "paper-proof-links";
    function declaration([name, module, line]) {
      const a = elem("a", name);
      a.href = root.dataset.root + "docs/" + module.split("/").map(encodeURIComponent).join("/") +
        ".html#" + encodeURIComponent(name);
      if (!index.revision || !index.repository) return a;
      const group = elem("span");
      const source = elem("a", ui.source);
      source.href = "https://github.com/" + index.repository + "/blob/" + index.revision + "/" +
        module.split("/").map(encodeURIComponent).join("/") + ".lean" + (line ? "#L" + line : "");
      group.append(a, " (", source, ")"); return group;
    }
    links.append(declaration(edge.from), elem("span", ui.uses), declaration(edge.to));
    box.replaceChildren(caption, elem("p", format(ui.references, {count: edge.count})), links);
    const record = byKey.get(owner);
    if (record) {
      const a = elem("a", ui.showPaper); a.href = "#" + encodeURIComponent(record.id);
      box.append(a);
    }
  }
  function draw(rows) {
    const section = byId("paper-map"), network = byId("paper-network");
    wires?.disconnect();
    section.hidden = !index?.graphSha256;
    if (section.hidden) return;
    const usage = new Map();
    for (const row of rows) {
      for (const key of Object.keys(row.edges)) {
        if (!usage.has(key)) usage.set(key, []);
        usage.get(key).push(row);
      }
    }
    const ordered = [...usage.keys()].sort((a,b) => usage.get(b).length - usage.get(a).length || collator.compare(a,b));
    network.replaceChildren();
    const evidence = byId("paper-evidence");
    evidence.replaceChildren();
    if (!ordered.length) {
      network.append(elem("p", ui.noEdges));
      evidence.hidden = true;
      return;
    }
    evidence.hidden = false;
    focused = usage.has(concept.value) ? concept.value : usage.has(focused) ? focused : ordered[0];
    const related = usage.get(focused);
    if (!related.some(r => r.id === selected)) selected = related[0].id;
    const grid = elem("div"); grid.className = "paper-map-grid";
    const column = title => {
      const box = elem("div"); box.className = "paper-map-column";
      box.append(elem("strong", title)); return box;
    };
    const left = column(ui.paper), center = column(ui.concept), right = column(ui.upstream);
    function edgeButton(parent, label, owner, target, edge, isCurrent) {
      const el = button(label, () => {
        grid.querySelectorAll("button").forEach(b => b.setAttribute("aria-pressed", String(b === el)));
        if (byKey.has(owner)) {
          selected = owner; paperFocus = "";
          rows.forEach(r => r.card.classList.toggle("paper-selected", r.id === owner));
        }
        showEvidence(edge, owner, target);
      });
      el.setAttribute("aria-pressed", String(isCurrent)); parent.append(el);
    }
    const visible = related.slice(0, 3);
    if (!visible.some(r => r.id === selected)) visible[visible.length - 1] = byKey.get(selected);
    for (const row of visible) edgeButton(left, row.id, row.id, focused, row.edges[focused], row.id === selected);
    const choose = elem("select"); choose.setAttribute("aria-label", ui.chooseConcept);
    const choices = paperFocus && rows.some(row => row.id === paperFocus)
      ? Object.keys(byKey.get(paperFocus).edges).sort(collator.compare) : ordered;
    for (const name of (concept.value ? [concept.value] : choices)) choose.add(new Option(name, name));
    choose.value = focused;
    choose.addEventListener("change", () => {
      focused = choose.value; draw(rows);
      network.querySelector("select").focus();
    });
    center.append(choose);
    const upstream = Object.entries(index.concepts[focused] || {}).sort(([a,x],[b,y]) => y.count-x.count || collator.compare(a,b));
    for (const [name, edge] of upstream.slice(0, 3)) edgeButton(right, name, focused, name, edge, false);
    if (upstream.length > 3) {
      const more = elem("select");
      more.setAttribute("aria-label", ui.upstream);
      more.add(new Option(ui.chooseConcept, ""));
      for (const [name] of upstream) more.add(new Option(name, name));
      more.addEventListener("change", () => {
        if (more.value) {
          grid.querySelectorAll("button").forEach(b => b.setAttribute("aria-pressed", "false"));
          showEvidence(index.concepts[focused][more.value], focused, more.value);
        }
      });
      right.append(more);
    }
    if (!upstream.length) right.append(elem("small", ui.noUpstream));
    function arrow() {
      const span = elem("span", "→"); span.className = "paper-connection";
      span.setAttribute("aria-hidden", "true"); return span;
    }
    grid.append(left, arrow(), center, arrow(), right); network.append(grid);
    wires = connectColumns(grid, left, choose, right);
    showEvidence(byKey.get(selected).edges[focused], selected, focused);
    rows.forEach(r => r.card.classList.toggle("paper-selected", r.id === selected));
  }
  function paint() {
    const words = normal(query.value).trim().split(/\s+/).filter(Boolean);
    const low = Number(from.value), high = Number(to.value);
    matching = records.filter(r =>
      (collection.value === "all" || r.card.dataset[collection.value === "catalog" ? "catalog" : "reference"] === "1") &&
      (chapter.value === "all" || r.card.dataset.section === chapter.value) &&
      (!onlyLinked.checked || r.card.dataset.formalized === "1") &&
      (!low || r.year !== null && r.year >= low) && (!high || r.year !== null && r.year <= high) &&
      (!concept.value || Object.hasOwn(r.edges, concept.value)) && words.every(w => r.text.includes(w))
    );
    matching.sort((a,b) => {
      let order;
      if (sort.value === "by_title") order = collator.compare(a.title, b.title);
      else if (sort.value === "by_concepts") order = Object.keys(b.edges).length - Object.keys(a.edges).length;
      else if (a.year === null || b.year === null) order = Number(a.year === null)-Number(b.year === null);
      else order = sort.value === "oldest" ? a.year-b.year : b.year-a.year;
      return order || collator.compare(a.id, b.id);
    });
    const pages = Math.ceil(matching.length / pageSize);
    page = Math.min(page, Math.max(0, pages-1));
    const start = page * pageSize, shown = matching.slice(start, start+pageSize);
    for (const r of records) { r.card.hidden = true; r.card.classList.remove("paper-selected"); }
    const visible = document.createDocumentFragment();
    for (const r of shown) { r.card.hidden = false; visible.append(r.card); }
    list.prepend(visible);
    byId("explorer-status").textContent = low && high && low>high ? ui.invalidYears : matching.length ?
      format(ui.range, {start:start+1, end:start+shown.length, matched:matching.length}) : ui.empty;
    byId("paper-pages").hidden = pages <= 1;
    byId("paper-page").textContent = format(ui.page, {page:page+1, pages});
    byId("paper-prev").disabled = page === 0;
    byId("paper-next").disabled = page+1 >= pages;
    draw(shown);
  }
  function reset() {
    query.value = ""; from.value = ""; to.value = ""; chapter.value = "all"; concept.value = "";
    onlyLinked.checked = false; collection.selectedIndex = 0; sort.selectedIndex = 0;
    page = 0; focused = ""; selected = ""; paperFocus = "";
  }
  function openHash() {
    let key;
    try { key = decodeURIComponent(location.hash.slice(1)); } catch { return; }
    const r = byKey.get(key);
    if (!r) return;
    if (!matching.includes(r)) { reset(); collection.value = r.card.dataset.catalog === "1" ? "catalog" : r.card.dataset.reference === "1" ? "references" : "all"; paint(); }
    page = Math.floor(matching.indexOf(r)/pageSize); selected = key; paperFocus = "";
    focused = Object.keys(r.edges)[0] || ""; paint();
    r.card.scrollIntoView({block:"start"});
  }
  controls.hidden = false;
  for (const control of [query,chapter,collection,from,to,sort,concept,onlyLinked]) {
    control.addEventListener(control === query ? "input" : "change", () => { page=0; selected=""; focused=""; paperFocus=""; paint(); });
  }
  byId("paper-reset").addEventListener("click", () => { reset(); paint(); });
  byId("paper-prev").addEventListener("click", () => { page--; paperFocus=""; paint(); });
  byId("paper-next").addEventListener("click", () => { page++; paperFocus=""; paint(); });
  window.addEventListener("hashchange", openHash);
  paint(); openHash();
  try {
    const response = await fetch(root.dataset.root + "assets/paper-index.json" +
      (root.dataset.revision ? "?revision=" + encodeURIComponent(root.dataset.revision) : ""));
    if (!response.ok) throw new Error("Paper index unavailable");
    const data = await response.json();
    if (data.version !== 1 || (root.dataset.revision && root.dataset.revision !== data.revision))
      throw new Error("Mismatched paper index");
    index = data;
    const names = new Set();
    for (const r of records) {
      const paper = index.papers[r.card.dataset.paperId];
      if (!paper) continue;
      r.edges = paper.concepts;
      const keys = Object.keys(r.edges);
      if (!keys.length) continue;
      keys.forEach(key => names.add(key)); r.text += " " + normal(keys.join(" "));
      r.card.querySelector(".bib-links").append(button(format(ui.inspect, {count:keys.length}), () => {
        selected = r.id; paperFocus = r.id; focused = concept.value || keys[0]; paint();
        const picker = byId("paper-network").querySelector("select"); picker?.focus();
      }));
    }
    for (const name of [...names].sort(collator.compare)) concept.add(new Option(name, name));
    paint(); openHash();
  } catch {
    byId("paper-index-error").hidden = false;
  }
}
