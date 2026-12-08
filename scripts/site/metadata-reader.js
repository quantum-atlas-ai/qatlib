// Browser-only filtering and disclosure for the statically rendered Metadata v4 reader.
(() => {
  const root = document.querySelector(".metadata-reader");
  if (!root) return;
  const copy = async (text, button) => {
    try {
      await navigator.clipboard.writeText(text);
      const previous = button.textContent;
      button.textContent = "Copied";
      setTimeout(() => { button.textContent = previous; }, 1200);
    } catch (error) {
      button.textContent = "Copy failed";
      console.error(error);
    }
  };
  root.addEventListener("click", event => {
    const button = event.target.closest("button");
    if (!button) return;
    if (button.dataset.copy !== undefined) {
      copy(button.dataset.copy, button);
      return;
    }
    if (button.dataset.toggle) {
      const target = document.getElementById(button.dataset.toggle);
      if (!target) return;
      target.hidden = !target.hidden;
      button.setAttribute("aria-expanded", String(!target.hidden));
    }
  });
  // The immutable paired Metadata data is stored once for both locales.
  // Fetch one verified physical shard only when a theorem is disclosed.
  const metadataBase = new URL("../metadata-v4/", document.currentScript.src);
  const responses = new Map();
  const data = path => {
    if (!responses.has(path)) {
      responses.set(path, fetch(new URL(path, metadataBase)).then(response => {
        if (!response.ok) throw new Error(`Metadata request failed: ${response.status}`);
        return response.json();
      }).catch(error => { responses.delete(path); throw error; }));
    }
    return responses.get(path);
  };
  const element = (tag, value, className) => {
    const node = document.createElement(tag);
    node.textContent = value;
    if (className) node.className = className;
    return node;
  };
  const copyButton = (label, value) => {
    const button = element("button", label);
    button.type = "button";
    button.dataset.copy = value;
    return button;
  };
  const hydrate = async details => {
    if (!details.open || details.dataset.loaded || details.dataset.loading) return;
    details.dataset.loading = "1";
    const target = details.querySelector("[data-theorem-detail]");
    target.textContent = "Loading exact Lean declaration…";
    try {
      const index = await data("theorems.json");
      const fqn = details.dataset.theoremFqn;
      const shard = details.dataset.shard;
      let registry = index;
      if (index.format === "qatlib-theorem-shards-v1") {
        if (!/^[0-9a-f]$/.test(shard) ||
            !index.shards.some(row => row.prefix === shard && row.file === `theorems/${shard}.json`))
          throw new Error("Missing paired theorem shard");
        registry = await data(`theorems/${shard}.json`);
      }
      const theorem = registry[fqn];
      if (!theorem || !theorem.statement) throw new Error("Missing exact declaration");
      const info = element("p", `${theorem.module} · ${theorem.file}`, "mr-muted");
      const actions = element("div", "", "mr-actions");
      actions.append(copyButton("Copy import", `import ${theorem.module}`),
                     copyButton("Copy #check", `#check ${fqn}`),
                     copyButton("Copy statement", theorem.statement));
      if (root.dataset.readerSourcePrefix) {
        const link = element("a", "Source");
        link.href = root.dataset.readerSourcePrefix + theorem.file.split("/").map(encodeURIComponent).join("/");
        actions.append(link);
      }
      const pre = element("pre", "", "mr-statement");
      pre.append(element("code", theorem.statement));
      const expanded = [info, actions];
      if (details.dataset.noteTruncated && theorem.note_source !== "formal_statement") {
        const full = element("div", "", "mr-theorem-note");
        full.append(element("strong", "Full Note: "), document.createTextNode(theorem.note));
        expanded.push(full);
      }
      expanded.push(pre);
      target.replaceChildren(...expanded);
      details.dataset.loaded = "1";
    } catch (error) {
      target.textContent = "Exact declaration could not be loaded. Use the API reference above or reopen to retry.";
      console.error(error);
    } finally {
      delete details.dataset.loading;
    }
  };
  root.addEventListener("toggle", event => {
    if (event.target.matches("details[data-theorem-fqn]")) hydrate(event.target);
  }, true);
  const catalog = root.matches("[data-reader-catalog]") ? root : root.querySelector("[data-reader-catalog]");
  if (!catalog) return;
  const cards = [...catalog.querySelectorAll("[data-reader-item]")];
  const controls = [...catalog.querySelectorAll("[data-reader-filter]")];
  const status = catalog.querySelector("[data-reader-status]");
  const apply = () => {
    const values = Object.fromEntries(controls.map(control => [control.dataset.readerFilter, control.value.trim().toLowerCase()]));
    let shown = 0;
    for (const card of cards) {
      const haystack = card.dataset.search;
      const visible = (!values.search || haystack.includes(values.search))
        && (!values.level || card.dataset.level.toLowerCase() === values.level)
        && (!values.grade || card.dataset.grade.toLowerCase().split(" ").includes(values.grade))
        && (!values.domain || card.dataset.domain.split(" ").includes(values.domain));
      card.hidden = !visible;
      shown += visible ? 1 : 0;
    }
    if (status) status.textContent = `${shown} / ${cards.length}`;
  };
  controls.forEach(control => control.addEventListener(control.tagName === "INPUT" ? "input" : "change", apply));
  apply();
})();
