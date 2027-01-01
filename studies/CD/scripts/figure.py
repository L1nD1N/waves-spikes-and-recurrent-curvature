"""Write the two exact-profile panels using only the standard library."""
from pathlib import Path

def values(u):
    v=u*u
    scale=(1+v)**4
    return (6*(v**4-26*v**3+460*v**2-502*v+35)/scale,
            12*u*(v**3-85*v**2+323*v-103)/scale)

def panel(side):
    title=(r'Kretschmann $F_\infty$',r'Oriented dual $G_\infty$')[side]
    color=('tealfig','orangefig')[side]
    out=[r'\begin{tikzpicture}[x=11.4mm,y=0.087mm,font=\footnotesize]',
         r'\node[anchor=south,text=ink] at (0,239) {\small\bfseries '+title+'};',
         r'\fill[blue!2] (-2.4,-221) rectangle (2.4,221);',
         r'\foreach \s in {-200,-100,0,100,200}{',
         r' \draw[thin,gray!25] (-2.4,\s)--(2.4,\s);',
         r' \node[anchor=east,text=ink] at (-2.4,\s) {$\s$};}',
         r'\foreach \s in {-2,-1,0,1,2}{',
         r' \node[anchor=north,text=ink] at (\s,-224) {$\s$};}',
         r'\foreach \s in {-1,0,1}{\draw[dashed,thin,gray!55] (\s,-221)--(\s,221);}',
         r'\draw[thin,gray!70] (-2.4,0)--(2.4,0);',
         r'\draw['+color+r',line width=1.1pt,line join=round] plot coordinates {']
    for i in range(-144,145):
        u=i/60
        out.append(f' ({u:.5f},{values(u)[side]:.5f})')
    out.append('};')
    for u in (-1,0,1):
        out.append(r'\filldraw[fill='+color+r',draw=white,line width=.6pt] '
                   f'({u},{values(u)[side]:.0f}) circle [radius=2.1pt];')
    out.append(r'\end{tikzpicture}')
    return '\n'.join(out)

body=r"""\begin{figure}[htbp]
\centering
\definecolor{tealfig}{RGB}{0,101,110}
\definecolor{orangefig}{RGB}{165,69,28}
"""+panel(0)+'\n'+r'\hspace{3mm}'+'\n'+panel(1)+'\n'+r"""\caption{The two scaled curvature profiles on one late group slice,
as functions of the signed coordinate $u$. The dots mark $-1,0,1$.
The central value of $F_\infty$ is positive and its two flanking
values are negative. The dual reading distinguishes the two flanks.
The curves are evaluations of \eqref{eq:profile}.}
\label{fig:profile}
\end{figure}
"""
(Path(__file__).resolve().parents[1]/'paper/figure.tex').write_text(
    body,encoding='utf-8',newline='\n')
