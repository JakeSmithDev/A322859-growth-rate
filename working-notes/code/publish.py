"""Typeset either the core proof or the full paper from the Markdown sources.
Create the ReportLab figures first with code/figures.py.
"""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import os

ROOT=Path(__file__).resolve().parents[1]
PAPER=ROOT/'paper'
TEMP=ROOT/'tmp'/'pdfs'
OUT=ROOT/'output'
groups={
    "1":("The exponential rate","THE LIMIT AND ITS VALUE"),
    "7":("The leading constant","THE LEADING CONSTANT"),
    "12":("Exact enumeration","COUNTS, OTHER LINEAR SCORES AND THE CONSTANT"),
    "13":("General scores",None),
    "15":("Certifying the constant",None),
    "16":("Parity and residues","THE FIRST CORRECTION"),
    "23":("First-order coefficients",None),
    "24":("Varying the slope","SLOPES THAT VARY WITH SIZE"),
    "26":("Higher orders","HIGHER ORDERS"),
    "33":("A rational series for the rate","RATIONAL SERIES AND FURTHER CONSEQUENCES"),
    "35":("Periods three, six and eight",None), "36":("A finite-size bound",None),
    "37":("Conditioning on a half-set",None),
    "38":("The largest summand",None), "39":("Score collisions",None), "40":("Collision weights",None),
    "41":("The smallest summand",None),
    "42":("Prefactors across slopes",None),
    "43":("Growing a valid permutation",None),
    "44":("Columns and occupied scores",None),
    "45":("Exact obstruction to extension",None),
    "A":("Rational witness","APPENDICES"),
    "B":("Local and global statistics",None),
    "C":("Certifying the corrections",None),
    "D":("Checks and limitations",None)
}
def find_pandoc():
    binary=shutil.which('pandoc')
    if binary:return binary
    import pypandoc
    return pypandoc.get_pandoc_path()

def contents(full):
    sources=[]
    for f in sorted((ROOT/'research').glob('*.md')):
        if not full and not (f.name[:2].isdigit() and int(f.name[:2])<=6 or f.stem=='appendix-a'):
            continue
        sources.append(f.read_text(encoding='utf8').strip())
    if full:
        guide=(PAPER/'guide.md').read_text(encoding='utf8').strip()
        sources[0]=sources[0].replace('## 1. Audit',guide+'\n\n## 1. Audit',1)
    return '\n\n'.join(sources)+'\n'

def markdown_to_tex(markdown):
    p=subprocess.run([find_pandoc(),'-f','markdown+tex_math_dollars-auto_identifiers-smart',
                      '-t','latex','--syntax-highlighting=none',
                      '--columns=400','--wrap=none','--top-level-division=chapter'],
                     input=markdown.encode(),stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if p.returncode or p.stderr:raise RuntimeError(p.stderr.decode(errors='replace'))
    return p.stdout.decode().replace('\r','')

def prepare(tex,full):
    # The source headings and tags are explicit throughout both editions.
    tex=re.sub(r'^\\chapter\{.*?\}',r'\\pdfbookmark[0]{The main theorem}{main}\\bighead{The main theorem}',tex)
    tex=tex.replace('–','-').replace('—','-').replace('‑','-')
    tex=re.sub(r'\{\\(cal|rm|bf)\s*([A-Za-z0-9]+)\}',r'\\math\1{\2}',tex)
    tex=tex.replace(r'\mathbf{1}',r'\symbf{1}').replace(r'\mathbf1',r'\symbf{1}')
    tex=re.sub(r'\\textbf\{(PROVED|HEURISTIC|CITED|NUMERICAL) · ([^}]+)\}',r'\\claim{\1}{\2}',tex)
    tex=re.sub(r'\\textbf\{(PROVED|HEURISTIC|CITED|NUMERICAL)\.\}',r'\\plainclaim{\1}',tex)
    tex=tex.replace(r'\def\LTcaptype{none}',r'\tighttable\def\LTcaptype{none}')
    tex=tex.replace(r'\begin{verbatim}',r'\begin{samepage}\begingroup\fontsize{9.2}{10.2}\selectfont\setlength{\topsep}{3pt}\begin{verbatim}')
    tex=tex.replace(r'\end{verbatim}',r'\end{verbatim}'+'\n'+r'\endgroup\end{samepage}')
    tex=tex.replace(r'\texttt{code/',r'\texttt{code/\allowbreak{}')
    tex=tex.replace(r'\texttt{data/',r'\texttt{data/\allowbreak{}')
    # Convert equation references in prose only.
    tags=set(re.findall(r'\\tag\{([^}]+)\}',tex))
    chunks=re.split(r'(\\\(.*?\\\)|\\\[.*?\\\])',tex,flags=re.S)
    for i,chunk in enumerate(chunks):
        if i%2:
            chunks[i]=re.sub(r'\\tag\{([^}]+)\}',r'\\tag{\1}\\label{eq:\1}',chunk)
        else:
            def ref(m):
                tag=m[1]
                if tag not in tags:return m[0]
                return r'\hyperref[eq:'+tag+']{('+tag+')}'
            chunks[i]=re.sub(r'(?<![\w])\((\d+[a-z]*|[A-Z]\.\d+)\)',ref,chunk)
    tex=''.join(chunks)
    toc=[]
    def section(m):
        num,title=m[1],m[2]
        if num in groups:
            text,group=groups[num]
            if group:toc.append(r'\tocgroup{'+group+'}')
            tag=r'\nextpart{'+text+'}'+'\n' if num!="1" else ("\\clearpage\n" if full else "")
        else:tag=''
        toc.append(r'\tocentry{'+num+'}{'+title+'}{head:'+num+'}')
        if num=='A':
            tag+=r'\begingroup\fontsize{10.35}{11.65}\selectfont\setlength{\parskip}{3pt}'+'\n'
        if num=='B':tag=r'\endgroup'+'\n'+tag
        return (tag+r'\Needspace{8\baselineskip}\hypertarget{sec-'+num+'}{}'+
                '\n'+m[0]+r'\label{head:'+num+'}')
    tex=re.sub(r'(?m)^\\section\{(?:Appendix )?([A-Z]|\d+)\. (.+)\}$',section,tex)
    tex=tex.replace(r'\subsection{Reading the proof}',
                    r'\pdfbookmark[1]{Reading the proof}{guide}\subsection*{Reading the proof}')
    tex=tex.replace(r'\subsection{',r'\Needspace{5\baselineskip}'+'\n'+r'\subsection{')
    tex=tex.replace(r'correction in \hyperref[eq:85]{(85)}',r'correction in (85)')
    if not full:tex+='\n'+r'\endgroup'+'\n'
    else:
        sketch=(r'\par\Needspace{15\baselineskip}\noindent\includegraphics[width=\linewidth]{switch.pdf}'
                +'\n'+r'\captext{\badge{PROVED}\hspace{.45em} At the free pair \((2,0)\), the score \(-2\) already occurs at \((4,1)\). The switch replaces score 6 by the unused scores 0 and 4.}'+'\n')
        tex=tex.replace(r'\Needspace{5\baselineskip}'+'\n'+r'\subsection{5.2.',sketch+r'\Needspace{5\baselineskip}'+'\n'+r'\subsection{5.2.')
        def figure(place,name,caption,lines=18):
            nonlocal tex
            anchor=r'\Needspace{5\baselineskip}'+'\n'+r'\subsection{'+place
            if anchor not in tex:raise ValueError('missing location '+place)
            value=(r'\par\Needspace{'+str(lines)+r'\baselineskip}\noindent\includegraphics[width=\linewidth]{'+name+'.pdf}'
                   +'\n'+r'\captext{'+caption+'}\n')
            tex=tex.replace(anchor,value+anchor,1)
        figure('28.4.','crossing',
               r'\badge{PROVED}\hspace{.45em} On the left, each dashed diagonal preserves a score. On the right, filled dots are allowed indices, open circles are excluded upper endpoints, and the circled dot is the example \(k=3,\ i=8\).')
        figure('35.6.','thirds',
               r'\badge{PROVED}\hspace{.45em} Examples of (226) and (227) on a board of size 19. Each diagram shows six cells in an equality pattern, with row indices down the left and columns across the top. For the hexagon the central row is \((0+2+16)/3=6\). For either path the row step is \((18-0)/3=6\).',20)
        figure('40.7.','penalties',
               r'\badge{NUMERICAL}\hspace{.45em} The two paths use different penalties for triples and higher multiplicities. The right panel plots \(t_N(x)/x\) for each, with the value at zero taken by continuity. \badge{PROVED}\hspace{.3em} Both integrals on \([0,1]\) equal \(-\log\rho\) by (367).',18)
        if 'subsection{12.7.' in tex:
            figure('12.7.','ratios',
                   r'\badge{NUMERICAL}\hspace{.45em} Left, \(P_n/\rho^n\). Right, \((-1)^n n(P_n/(\rho P_{n-1})-1)\). Points use the exact counts. The dashed lines are \(C\) and \(\Delta_*\), computed independently of those counts.')
    # Cross-references to section numbers in the running text. Keep external
    # theorem links and their references to sections of other papers intact.
    numbers=set(re.findall(r'\\section\{(?:Appendix )?([A-D]|\d+)\.',tex))
    subnum=r'(?:[A-D]|\d+)\.\d+'
    numbers.update(re.findall(r'\\subsection\{('+subnum+r')\.',tex))
    tex=re.sub(r'\\subsection\{('+subnum+r')\.',
               r'\\hypertarget{sec-\1}{}\\subsection{\1.',tex)
    ident=r'(?:(?:[A-D]|\d+)\.\d+|[A-D]|\d+)\b'
    refs=re.compile(r'\b(?:Sections?|Appendix|Appendices) '+ident+
                    r'(?:(?:-|, | and | to | or |, and )'+ident+r')*')
    def link(match):
        def one(m):
            return r'\hyperlink{sec-'+m[0]+'}{'+m[0]+'}' if m[0] in numbers else m[0]
        return re.sub(r'\b'+ident,one,match[0])
    lines=[]
    for line in tex.splitlines():
        if not any(tok in line for tok in (r'\href','CITED','Their proof in Section 3',
                                            r'\section{',r'\subsection{')):
            line=refs.sub(link,line)
        lines.append(line)
    return '\n'.join(lines),'\n'.join(toc)+'\n'

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--core',action='store_true')
    p.add_argument('--stage',action='store_true',help='keep all products in tmp')
    p.add_argument('--counts',type=Path,default=ROOT/'data/counts.txt')
    p.add_argument('--tex-only',action='store_true')
    o=p.parse_args()
    name='A322859-core' if o.core else 'A322859-study'
    dest=TEMP/('core' if o.core else 'full')
    dest.mkdir(exist_ok=True,parents=True)
    md=contents(not o.core)
    tex,toc=prepare(markdown_to_tex(md),not o.core)
    n=max(int(line.split()[0]) for line in o.counts.read_text(encoding='ascii').splitlines() if line.strip())
    header=r'\newif\ifFull'+('\n'+(r'\Fullfalse' if o.core else r'\Fulltrue'))+'\n'+r'\newcommand{\LastIndex}{'+str(n)+'}\n'
    part=lambda file:(PAPER/file).read_text(encoding='utf8').strip()+'\n'
    doc=header+part('layout.tex')+part('front.tex')+tex+'\n'+r'\end{document}'+'\n'
    for pdf in ['profile.pdf','ratios.pdf','switch.pdf','crossing.pdf','thirds.pdf','penalties.pdf']:shutil.copyfile(TEMP/pdf,dest/pdf)
    write=lambda f,b:(dest/f).write_text(b,encoding='utf8',newline='\n')
    write(name+'.tex',doc)
    write(name+'.md',md)
    write('tocentries.tex',toc)
    print(name,len(md.split()),'words',tex.count(r'\tag{'),'tags',toc.count(r'\tocentry'),'headings')
    if o.tex_only:return
    args=['tectonic','--untrusted','--keep-logs','--keep-intermediates',name+'.tex']
    r=subprocess.run(args,cwd=dest,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    for f,b in [('stdout.txt',r.stdout),('stderr.txt',r.stderr)]:
        (dest/f).write_bytes(b)
    if r.returncode:
        print((r.stdout+r.stderr).decode(errors='replace').replace('\r','')[-1500:])
        raise SystemExit(r.returncode)
    logs=(dest/(name+'.log')).read_text(encoding='utf8',errors='replace')
    warnings=[line for line in logs.splitlines() if 'Warning' in line or 'Overfull' in line or 'Missing character' in line]
    print('warnings',len(warnings),'\n'+'\n'.join(warnings[:12]))
    from pypdf import PdfReader
    doc=PdfReader(dest/(name+'.pdf'))
    print('pages',len(doc.pages))
    if not o.stage:
        for ext in ['md','pdf']:
            directory=OUT/('pdf' if ext=='pdf' else 'markdown')
            directory.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(dest/(name+'.'+ext),directory/(name+'.'+ext))
if __name__=='__main__':main()
