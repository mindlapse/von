/* Von site — page behaviour that is not a diagram:
 *   sidebar toggle, instant search over the explained pages, declaration table filter,
 *   keyboard navigation for the proof steppers.
 */
'use strict';

(function () {
  /* ---------- sidebar ---------- */
  const toggle = document.querySelector('.navtoggle');
  const sidebar = document.getElementById('sidebar');
  if (toggle && sidebar) {
    toggle.addEventListener('click', () => {
      const open = sidebar.classList.toggle('open');
      toggle.setAttribute('aria-expanded', String(open));
    });
    sidebar.addEventListener('click', e => {
      if (e.target.tagName === 'A' && window.innerWidth <= 900) {
        sidebar.classList.remove('open');
        toggle.setAttribute('aria-expanded', 'false');
      }
    });
  }

  /* ---------- search ---------- */
  const input = document.getElementById('q');
  const results = document.getElementById('qres');
  let index = [];
  try {
    index = JSON.parse(document.getElementById('search-index').textContent || '[]');
  } catch (e) { index = []; }

  function score(entry, q) {
    const t = entry.t.toLowerCase();
    const words = q.toLowerCase().split(/\s+/).filter(Boolean);
    let s = 0;
    for (const w of words) {
      const at = t.indexOf(w);
      if (at < 0) return -1;
      s += at === 0 ? 3 : t.includes(' ' + w) ? 2 : 1;
    }
    return s;
  }

  if (input && results) {
    let sel = -1;
    function show() {
      const q = input.value.trim();
      if (q.length < 2) { results.hidden = true; results.innerHTML = ''; sel = -1; return; }
      const hits = index.map(e => ({ e, s: score(e, q) })).filter(h => h.s >= 0)
        .sort((a, b) => b.s - a.s || a.e.t.localeCompare(b.e.t)).slice(0, 8);
      results.innerHTML = '';
      if (!hits.length) {
        results.appendChild(Object.assign(document.createElement('div'), { className: 'empty', textContent: 'No explained page matches. The full declaration list is on “All declarations”.' }));
      } else {
        hits.forEach((h, i) => {
          const a = document.createElement('a');
          a.href = h.e.u;
          a.innerHTML = `<span>${h.e.t}</span><span class="k">${h.e.k}</span>`;
          if (i === 0) a.classList.add('sel');
          results.appendChild(a);
        });
      }
      results.hidden = false;
      sel = hits.length ? 0 : -1;
    }
    input.addEventListener('input', show);
    input.addEventListener('focus', show);
    input.addEventListener('keydown', e => {
      const links = [...results.querySelectorAll('a')];
      if (e.key === 'Escape') { results.hidden = true; input.blur(); return; }
      if (!links.length) return;
      if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
        e.preventDefault();
        sel = (sel + (e.key === 'ArrowDown' ? 1 : links.length - 1)) % links.length;
        links.forEach((l, i) => l.classList.toggle('sel', i === sel));
      } else if (e.key === 'Enter' && sel >= 0) {
        e.preventDefault();
        location.href = links[sel].href;
      }
    });
    document.addEventListener('click', e => {
      if (!results.contains(e.target) && e.target !== input) results.hidden = true;
    });
    document.addEventListener('keydown', e => {
      if (e.key === '/' && document.activeElement !== input) { e.preventDefault(); input.focus(); }
    });
  }

  /* ---------- declaration table filter ---------- */
  const filter = document.getElementById('declfilter');
  if (filter) {
    const rows = [...document.querySelectorAll('table.decls tbody tr')];
    const count = document.getElementById('declcount');
    const run = () => {
      const q = filter.value.trim().toLowerCase();
      let shown = 0;
      for (const r of rows) {
        const hit = !q || r.textContent.toLowerCase().includes(q);
        r.style.display = hit ? '' : 'none';
        if (hit) shown++;
      }
      if (count) count.textContent = String(shown);
    };
    filter.addEventListener('input', run);
    const q = new URLSearchParams(location.search).get('q');
    if (q) { filter.value = q; }
    run();
  }

  /* ---------- keyboard on proof steps ---------- */
  const steps = [...document.querySelectorAll('.stepper > .step')];
  if (steps.length) {
    steps.forEach((step, i) => {
      step.tabIndex = 0;
      step.addEventListener('keydown', e => {
        if (e.key === 'Enter' || e.key === ' ') {
          e.preventDefault();
          const section = step.closest('.walkthrough');
          const canvas = section?.querySelector('figure[data-viz="proofviz"] .viz-canvas');
          if (canvas && canvas._setStep) canvas._setStep(i);
        }
      });
    });
  }

  /* ---------- reading progress on long pages ---------- */
  const bar = document.createElement('div');
  bar.style.cssText = 'position:fixed;left:0;top:0;height:2px;background:var(--accent);width:0;z-index:60;transition:width .1s';
  document.body.appendChild(bar);
  const upd = () => {
    const h = document.documentElement;
    const p = h.scrollTop / Math.max(1, h.scrollHeight - h.clientHeight);
    bar.style.width = (p * 100).toFixed(1) + '%';
  };
  document.addEventListener('scroll', upd, { passive: true });
  upd();
})();
