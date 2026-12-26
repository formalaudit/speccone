(() => {
  if (window.specConeReady) return;
  window.specConeReady = true;
  document.documentElement.dataset.specTheme = window.matchMedia("(prefers-color-scheme: dark)").matches ? "dark" : "light";
  const reports = new WeakMap();
  const root = document.documentElement;
  const tabButtons = () => [...document.querySelectorAll(".sc-tabs [role=tab]")];
  const selects = (button) => {
    for (const item of tabButtons()) {
      const active = item === button;
      item.setAttribute("aria-selected", String(active));
      item.tabIndex = active ? 0 : -1;
      document.getElementById(item.getAttribute("aria-controls")).hidden = !active;
    }
    button.focus({preventScroll: true});
    button.scrollIntoView({block: "nearest", inline: "nearest"});
  };
  document.addEventListener("keydown", (e) => {
    if (!e.target.closest(".sc-tabs [role=tab]")) return;
    const tabs = tabButtons();
    const index = tabs.indexOf(e.target);
    const keys = {ArrowRight: (index + 1) % 4, ArrowLeft: (index + 3) % 4, Home: 0, End: 3};
    if (Object.hasOwn(keys, e.key)) {
      e.preventDefault();
      selects(tabs[keys[e.key]]);
    }
  });
  document.addEventListener("click", async (e) => {
    const button = e.target.closest(".sc button");
    if (!button) return;
    if (button.getAttribute("role") === "tab") return selects(button);
    const {action, download} = button.dataset;
    if (action === "theme") {
      const dark = getComputedStyle(button).getPropertyValue("--is-dark").trim() === "1";
      root.dataset.specTheme = dark ? "light" : "dark";
    } else if (action === "workflow") {
      document.getElementById("copy-status").textContent = "";
      document.getElementById("workflow").showModal();
    } else if (action === "close") {
      button.closest("dialog").close();
    } else if (action === "copy") {
      const code = document.getElementById("action-code");
      const status = document.getElementById("copy-status");
      try {
        await navigator.clipboard.writeText(code.textContent);
        status.textContent = "Copied";
      } catch {
        const range = document.createRange();
        range.selectNodeContents(code);
        getSelection().removeAllRanges();
        getSelection().addRange(range);
        status.textContent = "Selected. Use Ctrl+C or ⌘C.";
      }
    } else if (action === "clear") {
      const tool = button.closest(".sc-tool");
      for (const field of tool.querySelectorAll("input,textarea")) field.value = "";
      tool.querySelector(".sc-status").textContent = "";
      tool.querySelector(".sc-output").replaceChildren();
      reports.delete(tool);
    } else if (download) {
      const files = {ledger:"ledger.json", sarif:"results.sarif", markdown:"summary.md", diff:"diff.json"};
      const report = reports.get(button.closest(".sc-tool"));
      if (!report || !Object.hasOwn(files, download)) return;
      const data = download === "markdown" ? report.markdown : JSON.stringify(report[download], null, 2);
      const url = URL.createObjectURL(new Blob([data], {type:"application/octet-stream"}));
      const anchor = document.createElement("a");
      anchor.href = url;
      anchor.download = "speccone-" + files[download];
      document.body.append(anchor);
      anchor.click();
      anchor.remove();
      setTimeout(() => URL.revokeObjectURL(url), 3000);
    }
  });
  document.addEventListener("submit", async (e) => {
    const form = e.target.closest("form[data-endpoint]");
    if (!form) return;
    e.preventDefault();
    if (form.getAttribute("aria-busy") === "true") return;
    const tool = form.closest(".sc-tool");
    const output = tool.querySelector(".sc-output");
    const status = tool.querySelector(".sc-status");
    const fields = Object.fromEntries(new FormData(form));
    const file = fields.archive;
    const {before_file: before, after_file: after} = fields;
    delete fields.archive;
    delete fields.before_file;
    delete fields.after_file;
    let endpoint = form.dataset.endpoint;
    let body = JSON.stringify(fields);
    let type = "application/json";
    output.replaceChildren();
    reports.delete(tool);
    if (before?.name || after?.name) {
      if (Object.values(fields).some(Boolean)) {
        status.textContent = "Choose either a pair of archives or GitHub revisions.";
        return;
      }
      if (!before?.size || !after?.size || before.size + after.size > 25000000) {
        status.textContent = "Choose two nonempty archives, up to 25 MB combined.";
        return;
      }
      endpoint = "diff-upload";
      type = "application/octet-stream";
      const length = new DataView(new ArrayBuffer(4));
      length.setUint32(0, before.size);
      body = new Blob([length, before, after]);
    } else if (file && file.name) {
      if (fields.url || fields.ref) {
        status.textContent = "Choose either an archive or a GitHub URL with a revision.";
        return;
      }
      if (file.size > 25000000) {
        status.textContent = "Choose a ZIP or tar archive up to 25 MB.";
        return;
      }
      endpoint = "upload";
      type = "application/octet-stream";
      // Length-prefixed UTF-8 paper, followed by raw archive bytes. No filenames or paths.
      const paper = new TextEncoder().encode(fields.tex_text || "");
      const length = new DataView(new ArrayBuffer(4));
      length.setUint32(0, paper.byteLength);
      body = new Blob([length, paper, file]);
    }
    form.setAttribute("aria-busy", "true");
    for (const field of form.elements) field.disabled = true;
    status.textContent = "Reading source and tracing dependencies…";
    try {
      const response = await fetch("./api/" + endpoint, {
        method: "POST", body, headers: {"Content-Type":type, "X-SpecCone":"1"},
        mode: "same-origin", credentials: "omit", redirect: "error", cache: "no-store",
        signal: AbortSignal.timeout(12000)
      });
      const report = await response.json();
      if (!response.ok) {
        status.textContent = report.error || "Audit unavailable. Please retry.";
        return;
      }
      reports.set(tool, report);
      status.textContent = "Static review ready.";
      // Only the escaped HTML fragment from our same-origin renderer enters this sink.
      output.innerHTML = report.html;
      output.focus({preventScroll:true});
      output.scrollIntoView({block:"nearest"});
    } catch {
      status.textContent = "The server did not respond in time. Try a smaller input.";
    } finally {
      for (const field of form.elements) field.disabled = false;
      form.setAttribute("aria-busy", "false");
    }
  });
})();
