// ECMA-262 in Lean: the theme switch, the filter of the table of laws, folding the Lean, the table of contents'
// current entry. Every page reads in full without it.
(function () {
  "use strict";
  var root = document.documentElement;
  root.classList.add("js");

  function load(k) { try { return localStorage.getItem(k); } catch (e) { return null; } }
  function save(k, v) { try { if (v === null) localStorage.removeItem(k); else localStorage.setItem(k, v); } catch (e) { /* none */ } }

  // Default to light mode; toggle between light and dark.
  var order = ["light", "dark"];
  function apply(t) {
    var mode = t === "dark" ? "dark" : "light";
    root.setAttribute("data-theme", mode);
    var label = mode === "dark" ? "Switch to light mode" : "Switch to dark mode";
      ["theme", "corner-theme"].forEach(function (id) {
        var b = document.getElementById(id);
        if (b) b.title = label;
      });
      ["step3-dbg-frame", "dbg-modal-frame"].forEach(function (id) {
        var f = document.getElementById(id);
        try { if (f && f.contentDocument) f.contentDocument.documentElement.setAttribute("data-theme", mode); } catch (e) { /* none */ }
      });
    }
  var theme = load("theme") === "dark" ? "dark" : "light";
  apply(theme);

  document.addEventListener("DOMContentLoaded", function () {
    apply(theme);
    var toggleTheme = function () {
      theme = theme === "dark" ? "light" : "dark";
      save("theme", theme);
      apply(theme);
    };
    var b = document.getElementById("theme");
    if (b) b.addEventListener("click", toggleTheme);
    var cb = document.getElementById("corner-theme");
    if (cb) cb.addEventListener("click", toggleTheme);

    // The table of laws or errata: rows whose text has every word typed.
    var input = document.getElementById("lawfilter");
    if (input) {
      var rows = Array.prototype.slice.call(document.querySelectorAll("tr[data-q]"));
      var count = document.querySelector(".filter-count");
      var run = function () {
        var words = input.value.toLowerCase().split(/\s+/).filter(Boolean);
        var shown = 0;
        rows.forEach(function (r) {
          var q = r.getAttribute("data-q");
          var ok = words.every(function (w) { return q.indexOf(w) >= 0; });
          r.hidden = !ok;
          if (ok) shown++;
        });
        count.textContent = words.length ? shown + " of " + rows.length : "";
      };
      input.addEventListener("input", run);
      run();
    }

    var folds = Array.prototype.slice.call(document.querySelectorAll("details.lean-fold"));
    var auxFolds = Array.prototype.slice.call(document.querySelectorAll("details.aux-fold"));

    // A link into a folded part opens every ancestor <details> (including folded auxiliary definitions).
    var revealId = function (id) {
      var el = id && document.getElementById(id);
      for (var e = el; e; e = e.parentElement) if (e.tagName === "DETAILS") e.open = true;
      return el;
    };
    var reveal = function () {
      revealId(decodeURIComponent(location.hash.slice(1)));
    };
    window.addEventListener("hashchange", reveal);
    reveal();
    document.addEventListener("click", function (e) {
      var a = e.target.closest ? e.target.closest('a[href^="#"]') : null;
      if (!a) return;
      var id = decodeURIComponent(a.getAttribute("href").slice(1));
      if (id) revealId(id);
    });

    // Printing shows every fold.
    var closed = [];
    window.addEventListener("beforeprint", function () {
      closed = folds.concat(auxFolds).filter(function (d) { return !d.open; });
      closed.forEach(function (d) { d.open = true; });
    });
    window.addEventListener("afterprint", function () { closed.forEach(function (d) { d.open = false; }); });

    // Header dropdown menus: opening one closes the others; clicking outside or pressing Escape closes all.
    var navMenus = Array.prototype.slice.call(document.querySelectorAll("details.nav-menu"));
    if (navMenus.length) {
      navMenus.forEach(function (m) {
        m.addEventListener("toggle", function () {
          if (m.open) {
            navMenus.forEach(function (other) { if (other !== m) other.open = false; });
          }
        });
      });
      document.addEventListener("click", function (e) {
        navMenus.forEach(function (m) {
          if (m.open && !m.contains(e.target)) m.open = false;
        });
      });
      document.addEventListener("keydown", function (e) {
        if (e.key === "Escape" && navMenus.some(function (m) { return m.open; })) {
          e.preventDefault();
          e.stopImmediatePropagation();
          navMenus.forEach(function (m) { m.open = false; });
        }
      });
    }

    var tocd = document.getElementById("toc-details");
    if (tocd && window.matchMedia && window.matchMedia("(max-width: 69.99rem)").matches) tocd.open = false;

    // The table of contents marks the part being read.
    var toc = document.querySelector(".toc");
    if (toc && "IntersectionObserver" in window) {
      var links = {};
      Array.prototype.forEach.call(toc.querySelectorAll("a"), function (a) { links[decodeURIComponent(a.hash.slice(1))] = a; });
      var current = null;
      var obs = new IntersectionObserver(function (entries) {
        entries.forEach(function (en) {
          if (en.isIntersecting && links[en.target.id]) {
            if (current) current.classList.remove("here");
            current = links[en.target.id];
            current.classList.add("here");
          }
        });
      }, { rootMargin: "-10% 0px -80% 0px" });
      Object.keys(links).forEach(function (id) { var el = document.getElementById(id); if (el) obs.observe(el); });
    }

    // Live debugger modal overlay (shared across slides, examples, errata, spec-issues, and proposal pages).
    var modal = document.getElementById("dbg-modal");
    var modalFrame = document.getElementById("dbg-modal-frame");
    var modalClose = document.getElementById("dbg-modal-close");
    var modalReturnFocus = null;
    var onModalClosedDeck = null;

    var closeDbgModal = function () {
      if (!modal || modal.hidden) return false;
      modal.hidden = true;
      document.body.style.overflow = "";
      if (modalFrame) {
        modalFrame.onload = null;
        modalFrame.setAttribute("src", "about:blank");
      }
      if (onModalClosedDeck) {
        onModalClosedDeck();
      } else if (modalReturnFocus && modalReturnFocus.focus) {
        try { modalReturnFocus.focus({ preventScroll: true }); } catch (e) { /* none */ }
      }
      modalReturnFocus = null;
      return true;
    };

    var bindModalControls = function () {
      if (modalClose) modalClose.addEventListener("click", closeDbgModal);
      if (modal) modal.addEventListener("click", function (e) { if (e.target === modal) closeDbgModal(); });
    };
    bindModalControls();

    var ensureDbgModal = function () {
      if (modal && modalFrame) return;
      modal = document.createElement("div");
      modal.className = "dbg-modal";
      modal.id = "dbg-modal";
      modal.hidden = true;
      modal.setAttribute("role", "dialog");
      modal.setAttribute("aria-modal", "true");
      modal.setAttribute("aria-label", "Live specification debugger");
      var box = document.createElement("div");
      box.className = "dbg-modal-box";
      modalClose = document.createElement("button");
      modalClose.type = "button";
      modalClose.className = "theme dbg-modal-close";
      modalClose.id = "dbg-modal-close";
      modalClose.title = "Close debugger overlay (Esc)";
      modalClose.textContent = "× Close (Esc)";
      modalFrame = document.createElement("iframe");
      modalFrame.className = "dbg-modal-frame";
      modalFrame.id = "dbg-modal-frame";
      modalFrame.title = "Specification debugger";
      box.appendChild(modalClose);
      box.appendChild(modalFrame);
      modal.appendChild(box);
      document.body.appendChild(modal);
      bindModalControls();
    };

    var openDbgModal = function (url, triggerEl) {
      if (!url) return;
      ensureDbgModal();
      modalReturnFocus = triggerEl || document.activeElement || null;
      modalFrame.onload = function () {
        if (modal.hidden) return;
        try {
          if (modalFrame.contentDocument) modalFrame.contentDocument.documentElement.setAttribute("data-theme", theme);
          if (modalFrame.contentWindow) modalFrame.contentWindow.focus();
        } catch (e) { /* none */ }
      };
      modalFrame.setAttribute("src", url);
      modal.hidden = false;
      document.body.style.overflow = "hidden";
    };

    document.addEventListener("click", function (e) {
      var trigger = e.target.closest ? e.target.closest("[data-dbg-open]") : null;
      if (trigger && !e.metaKey && !e.ctrlKey && !e.shiftKey) {
        e.preventDefault();
        e.stopPropagation();
        openDbgModal(trigger.getAttribute("data-dbg-open"), trigger);
      }
    });

    document.addEventListener("keydown", function (e) {
      if (!e.ctrlKey && !e.metaKey && !e.altKey && e.key === "Escape" && modal && !modal.hidden) {
        e.preventDefault();
        e.stopImmediatePropagation();
        closeDbgModal();
      }
    });

    window.addEventListener("message", function (e) {
      if (e.origin !== location.origin || !e.data) return;
      if (e.data.type === "deck-escape" && modal && !modal.hidden) {
        closeDbgModal();
      }
    });

    // 16:9 slide deck with intra-slide step animations, control-free present mode, and live debugger overlay.
    var deck = document.getElementById("deck");
    if (deck) {
      var slides = Array.prototype.slice.call(deck.querySelectorAll(".slide"));
      var posEl = document.getElementById("deck-pos");
      var prevBtn = document.getElementById("deck-prev");
      var nextBtn = document.getElementById("deck-next");
      var presBtn = document.getElementById("deck-present");
      var step3Frame = document.getElementById("step3-dbg-frame");
      var sp = new URLSearchParams(location.search);
      var maxStepOf = function (i) {
        return parseInt(slides[i].getAttribute("data-max-step") || "0", 10) || 0;
      };

      var parseDeckLocation = function () {
        var h = decodeURIComponent(location.hash.replace(/^#/, "")).trim();
        if (h) {
          var m = /^(p)?(\d+)(?:\.(\d+))?$/i.exec(h);
          if (m) {
            var si = Math.max(0, Math.min(slides.length - 1, parseInt(m[2], 10) - 1));
            var st = m[3] ? Math.min(maxStepOf(si), parseInt(m[3], 10)) : 0;
            return { idx: si, step: st, presenting: !!m[1] || sp.has("present") };
          }
          for (var k = 0; k < slides.length; k++) {
            if (slides[k].id === h || (window.CSS && CSS.escape && slides[k].querySelector("#" + CSS.escape(h)))) {
              return { idx: k, step: 0, presenting: sp.has("present") };
            }
          }
        }
        var qi = Math.max(0, Math.min(slides.length - 1, (parseInt(sp.get("slide") || "1", 10) || 1) - 1));
        var qs = Math.min(maxStepOf(qi), Math.max(0, parseInt(sp.get("step") || "0", 10) || 0));
        return { idx: qi, step: qs, presenting: sp.has("present") };
      };

      var initLoc = parseDeckLocation();
      var idx = initLoc.idx;
      var step = initLoc.step;
      var presenting = initLoc.presenting;

      var prevIdx = -1;
      var syncDeck = function (writeHash) {
        var changedSlide = prevIdx !== -1 && prevIdx !== idx;
        prevIdx = idx;
        slides.forEach(function (s, i) {
          if (i === idx) {
            var wantStep = String(step);
            if (changedSlide && s.getAttribute("data-step") !== wantStep) {
              s.classList.add("snap-step");
              s.setAttribute("data-step", wantStep);
              void s.offsetWidth;
              s.classList.remove("snap-step");
            } else {
              s.setAttribute("data-step", wantStep);
            }
          }
          s.classList.toggle("active", i === idx);
        });
        root.classList.toggle("deck-present", presenting);
        if (posEl) posEl.textContent = (idx + 1) + " / " + slides.length;
        if (prevBtn) prevBtn.disabled = idx === 0 && step === 0;
        if (nextBtn) nextBtn.disabled = idx === slides.length - 1 && step >= maxStepOf(idx);
        // Lazy-load the inline Step 3 live debugger iframe only when revealed.
        if (step3Frame && slides[idx].id === "slide-step-3" && step >= 1 && !step3Frame.getAttribute("src")) {
          var ssrc = step3Frame.getAttribute("data-dbg-src");
          if (ssrc) step3Frame.setAttribute("src", ssrc);
        }
        if (writeHash !== false && window.history && history.replaceState) {
          var want = "#" + (presenting ? "p" : "") + (idx + 1) + (step > 0 ? "." + step : "");
          if (location.hash !== want) {
            history.replaceState(null, "", location.pathname + want);
          }
        }
      };

      window.addEventListener("hashchange", function () {
        var loc = parseDeckLocation();
        idx = loc.idx;
        step = loc.step;
        presenting = loc.presenting;
        syncDeck(false);
      });

      var advance = function () {
        var m = maxStepOf(idx);
        if (step < m) { step++; syncDeck(); }
        else if (idx < slides.length - 1) { idx++; step = 0; syncDeck(); }
      };

      var retreat = function () {
        if (step > 0) { step--; syncDeck(); }
        else if (idx > 0) { idx--; step = maxStepOf(idx); syncDeck(); }
      };

      var fsElement = function () {
        return document.fullscreenElement || document.webkitFullscreenElement || null;
      };

      var enterFullscreen = function () {
        try {
          var fn = root.requestFullscreen || root.webkitRequestFullscreen;
          if (fn && !fsElement()) {
            var p = fn.call(root);
            if (p && p.catch) p.catch(function () {});
          }
        } catch (e) { /* ignore when not in a user gesture */ }
      };

      var exitFullscreen = function () {
        try {
          var fn = document.exitFullscreen || document.webkitExitFullscreen;
          if (fn && fsElement()) {
            var p = fn.call(document);
            if (p && p.catch) p.catch(function () {});
          }
        } catch (e) { /* none */ }
      };

      var setPresent = function (on, useFs) {
        presenting = on;
        syncDeck();
        if (on && useFs !== false) enterFullscreen();
        else if (!on) exitFullscreen();
      };

      var onFsChange = function () {
        var inFs = !!fsElement();
        if (!inFs && presenting) {
          presenting = false;
          syncDeck();
        } else if (inFs && !presenting) {
          presenting = true;
          syncDeck();
        }
      };
      document.addEventListener("fullscreenchange", onFsChange);
      document.addEventListener("webkitfullscreenchange", onFsChange);

      var focusDeck = function () {
        try {
          if (document.activeElement && document.activeElement !== deck && document.activeElement.blur) {
            document.activeElement.blur();
          }
          window.focus();
          deck.focus({ preventScroll: true });
        } catch (e) {
          try { deck.focus(); } catch (e2) { /* none */ }
        }
      };

      onModalClosedDeck = function () {
        focusDeck();
        setTimeout(focusDeck, 0);
      };

      if (prevBtn) prevBtn.addEventListener("click", retreat);
      if (nextBtn) nextBtn.addEventListener("click", advance);
      if (presBtn) presBtn.addEventListener("click", function () { setPresent(true); });

      var isInlineDbgKey = function (e) {
        if (e.key === "F8" || e.key === "F9" || e.key === "F10" || e.key === "F11") return true;
        if (e.altKey) return false;
        return e.key === "c" || e.key === "C" || e.key === "n" || e.key === "N" ||
          e.key === "s" || e.key === "S" || e.key === "i" || e.key === "I" ||
          e.key === "o" || e.key === "O" || e.key === "b" || e.key === "g" || e.key === "r" ||
          e.key === "v" || e.key === "1" || e.key === "2" || e.key === "3";
      };

      var postInlineShift = function (on) {
        if (!step3Frame || slides[idx].id !== "slide-step-3" || step < 1) return;
        try {
          if (step3Frame.contentWindow) {
            step3Frame.contentWindow.postMessage({ type: "dbg-shift", shiftKey: !!on }, location.origin);
          }
        } catch (err) { /* none */ }
      };

      document.addEventListener("keyup", function (e) {
        if (e.key === "Shift") postInlineShift(false);
      });
      window.addEventListener("blur", function () { postInlineShift(false); });

      document.addEventListener("keydown", function (e) {
        if (e.ctrlKey || e.metaKey) return;
        if (modal && !modal.hidden) return;
        var tag = e.target && e.target.tagName;
        if (tag === "INPUT" || tag === "TEXTAREA" || tag === "SELECT") return;
        if (e.key === "Shift") postInlineShift(true);
        if (step3Frame && slides[idx].id === "slide-step-3" && step >= 1 && isInlineDbgKey(e)) {
          e.preventDefault();
          try {
            if (step3Frame.contentWindow) {
              step3Frame.contentWindow.postMessage({ type: "dbg-key", key: e.key, altKey: !!e.altKey, shiftKey: !!e.shiftKey }, location.origin);
            }
          } catch (err) { /* none */ }
          return;
        }
        if (e.altKey) return;
        if (e.key === "Enter" && e.target && e.target.hasAttribute && e.target.hasAttribute("data-dbg-open")) {
          e.preventDefault();
          openDbgModal(e.target.getAttribute("data-dbg-open"), e.target);
          return;
        }
        if (e.key === "Escape") {
          if (presenting) { e.preventDefault(); setPresent(false); }
        } else if (e.key === "f" || e.key === "F") {
          e.preventDefault();
          var canFs = !!(root.requestFullscreen || root.webkitRequestFullscreen);
          if (presenting && canFs && !fsElement()) enterFullscreen();
          else setPresent(!presenting);
        } else if (e.key === "ArrowRight" || e.key === "PageDown" || (e.key === " " && tag !== "BUTTON" && tag !== "A")) {
          e.preventDefault();
          advance();
        } else if (e.key === "ArrowLeft" || e.key === "PageUp") {
          e.preventDefault();
          retreat();
        } else if (e.key === "Home") {
          e.preventDefault();
          idx = 0; step = 0; syncDeck();
        } else if (e.key === "End") {
          e.preventDefault();
          idx = slides.length - 1; step = maxStepOf(idx); syncDeck();
        }
      });

      window.addEventListener("message", function (e) {
        if (e.origin !== location.origin || !e.data) return;
        if (e.data.type === "deck-escape" && (!modal || modal.hidden)) {
          focusDeck();
          if (presenting) setPresent(false);
        } else if (e.data.type === "deck-arrow" && (!modal || modal.hidden)) {
          focusDeck();
          if (e.data.key === "ArrowRight" || e.data.key === "PageDown") advance();
          else if (e.data.key === "ArrowLeft" || e.data.key === "PageUp") retreat();
          else if (e.data.key === "f" || e.data.key === "F") setPresent(!presenting);
          else if (e.data.key === "Home") { idx = 0; step = 0; syncDeck(); }
          else if (e.data.key === "End") { idx = slides.length - 1; step = maxStepOf(idx); syncDeck(); }
        }
      });

      syncDeck();
      if (window.requestAnimationFrame) {
        window.requestAnimationFrame(function () {
          window.requestAnimationFrame(function () { deck.classList.add("ready"); });
        });
      } else {
        deck.classList.add("ready");
      }
    }
  });
})();
