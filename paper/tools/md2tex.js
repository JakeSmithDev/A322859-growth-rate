// Convert paper/A322859-growth-rate.md to a standalone LaTeX file.
//
// usage: node md2tex.js <paper.md> <path to pandoc> <out.tex>
//
// The Markdown file is the source of the paper. This script only changes notation that
// was written for GitHub's Markdown renderer (equation numbers, row breaks in aligned
// displays, section numbers typed by hand) into ordinary LaTeX, runs pandoc on each part,
// and wraps the result in a preamble. It changes no wording.
const fs = require('fs');
const cp = require('child_process');

const [, , mdPath, pandocExe, outTex] = process.argv;
if (!mdPath || !pandocExe || !outTex) {
  console.error('usage: node md2tex.js <paper.md> <pandoc> <out.tex>');
  process.exit(2);
}
const BS = String.fromCharCode(92);
const lines = fs.readFileSync(mdPath, 'utf8').replace(/\r\n/g, '\n').split('\n');

function find(re) {
  const i = lines.findIndex((l) => re.test(l));
  if (i < 0) throw new Error('heading not found: ' + re);
  return i;
}
const title = lines[0].replace(/^# /, '').trim();
const author = lines[2].replace(/\*\*/g, '').trim();
const date = lines[4].trim();
const iAbs = find(/^## Abstract/);
const iIntro = find(/^## 1\. /);
const iAck = find(/^## Acknowledgments/);
const iRef = find(/^## References/);
const ackTitle = lines[iAck].replace(/^## /, '').trim();

const abstractMd = lines.slice(iAbs + 1, iIntro).join('\n').trim();
let bodyMd = lines.slice(iIntro, iAck).join('\n');
const ackMd = lines.slice(iAck + 1, iRef).join('\n').trim();
const refsMd = lines.slice(iRef + 1).join('\n').trim();

function prep(s) {
  // Equation numbers: a line "\qquad (N)" closing a display becomes \tag{N}.
  s = s.replace(new RegExp('^' + BS + BS + 'qquad ' + BS + '((' + BS + 'd+[a-z]?)' + BS + ')[ ' + BS + 't]*$', 'gm'), BS + 'tag{$1}');
  // Row breaks: \cr (used because GitHub eats a double backslash) becomes \\.
  s = s.replace(new RegExp(BS + BS + 'cr(?![A-Za-z])', 'g'), BS + BS);
  return s;
}
function headings(s) {
  let first = true;
  s = s.replace(/^## Appendix [A-Z]\. (.*)$/gm, (m, t) => {
    const out = (first ? 'APPENDIXMARKER\n\n' : '') + '## ' + t;
    first = false;
    return out;
  });
  s = s.replace(/^## \d+\. (.*)$/gm, '## $1');
  s = s.replace(/^### (?:\d+|[A-Z])\.\d+\. (.*)$/gm, '### $1');
  return s;
}
function pandoc(md) {
  const r = cp.spawnSync(
    pandocExe,
    ['-f', 'gfm+tex_math_dollars+smart-gfm_auto_identifiers', '-t', 'latex', '--shift-heading-level-by=-1', '--wrap=none'],
    { input: md, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 }
  );
  if (r.status !== 0) throw new Error('pandoc failed: ' + r.stderr);
  if (r.stderr && r.stderr.trim()) console.error('pandoc: ' + r.stderr.trim());
  return r.stdout.replace(/\r\n/g, '\n').trim();
}

const abstractTex = pandoc(prep(abstractMd));
let bodyTex = pandoc(headings(prep(bodyMd)));
if (!bodyTex.includes('APPENDIXMARKER')) throw new Error('appendix marker lost');
bodyTex = bodyTex.replace(/^APPENDIXMARKER$/m, BS + 'appendix');
// Layout only: a display belongs to the paragraph before it, and text that continues the
// sentence after a display (it starts with a lower-case letter) stays in that paragraph.
bodyTex = bodyTex.replace(new RegExp('\n\n' + BS + BS + BS + '[', 'g'), '\n' + BS + '[');
bodyTex = bodyTex.replace(new RegExp(BS + BS + BS + ']\n\n(?=[a-z])', 'g'), BS + ']\n');
// Layout only: a little space before each labelled statement and each proof.
bodyTex = bodyTex.replace(
  new RegExp('^(' + BS + BS + 'textbf{(?:Theorem|Lemma|Proposition|Remark|Computation|Check|Conventions)[ .])', 'gm'),
  BS + 'medskip' + BS + 'noindent $1'
);
bodyTex = bodyTex.replace(new RegExp('^(' + BS + BS + 'emph{Proof)', 'gm'), BS + 'smallskip' + BS + 'noindent $1');
const ackTex = pandoc(prep(ackMd));
let refsTex = pandoc(prep(refsMd));
// Reference labels in the form [1], [2], ... to match the citations in the text.
refsTex = refsTex.replace(BS + 'def' + BS + 'labelenumi{' + BS + 'arabic{enumi}.}', BS + 'def' + BS + 'labelenumi{[' + BS + 'arabic{enumi}]}');
if (!refsTex.includes('labelenumi{[')) throw new Error('reference labels not set');

const pre = String.raw`\documentclass[11pt]{article}
\usepackage[letterpaper,margin=1in]{geometry}
\usepackage{iftex}
\ifPDFTeX
  \usepackage[T1]{fontenc}
  \usepackage[utf8]{inputenc}
  \usepackage{lmodern}
\else
  \usepackage{fontspec}
\fi
\usepackage{amsmath,amssymb}
\usepackage{longtable,booktabs,array,calc}
\usepackage{xurl}
\usepackage[colorlinks=true,linkcolor=black,citecolor=black,urlcolor=blue]{hyperref}
\providecommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\setlength{\emergencystretch}{3em}
\allowdisplaybreaks[1]
\frenchspacing
`;

const out = [
  '% Generated from ' + mdPath.replace(/^.*[\\/]/, '') + ' by tools/md2tex.js. Edit the Markdown file, not this one.',
  pre,
  BS + 'title{' + title + '}',
  BS + 'author{' + author + '}',
  BS + 'date{' + date + '}',
  BS + 'hypersetup{pdftitle={' + title + '},pdfauthor={' + author + '}}',
  '',
  BS + 'begin{document}',
  BS + 'maketitle',
  '',
  BS + 'begin{abstract}',
  abstractTex,
  BS + 'end{abstract}',
  '',
  BS + 'noindent' + BS + 'textbf{2020 Mathematics Subject Classification.} Primary 05A16; Secondary 05A05, 60C05.',
  '',
  BS + 'noindent' + BS + 'textbf{Keywords.} permutations, asymptotic enumeration, entropy method, random greedy process, formal verification, OEIS A322859.',
  '',
  bodyTex,
  '',
  BS + 'section*{' + ackTitle + '}',
  '',
  ackTex,
  '',
  BS + 'section*{References}',
  '',
  refsTex,
  '',
  BS + 'end{document}',
  '',
].join('\n');
fs.writeFileSync(outTex, out);
const count = (re) => (out.match(re) || []).length;
console.log('wrote', outTex);
console.log('sections', count(/\\section\{/g), 'subsections', count(/\\subsection\{/g), 'tags', count(/\\tag\{/g), 'displays', count(/\\\[/g), 'tables', count(/\\begin\{longtable\}/g));
