window.MathJax = {
  tex: {
    // The arithmatex extension rewrites $...$ and $$...$$ to these delimiters.
    inlineMath: [["\\(", "\\)"]],
    displayMath: [["\\[", "\\]"]],
    processEscapes: true,
    processEnvironments: true,
    tags: "ams", // number equation/align environments, so \label and \eqref work
    macros: {
      // Shortcuts available on every page.
      N: "\\mathbb{N}",
      Z: "\\mathbb{Z}",
      Q: "\\mathbb{Q}",
      R: "\\mathbb{R}",
      C: "\\mathbb{C}",
      abs: ["\\left\\lvert #1 \\right\\rvert", 1],
      norm: ["\\left\\lVert #1 \\right\\rVert", 1],
    },
  },
  options: {
    // Only typeset what arithmatex marked as maths.
    ignoreHtmlClass: ".*|",
    processHtmlClass: "arithmatex",
  },
};
