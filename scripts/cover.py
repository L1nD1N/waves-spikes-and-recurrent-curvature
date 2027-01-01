"""Compute the two cover curves from the closed forms in Part D, Theorem 8."""
from fractions import Fraction
from pathlib import Path
import sys
def point(u,i):
    v=u*u
    F=6*(v**4-26*v**3+460*v**2-502*v+35)/(1+v)**4
    G=12*u*(v**3-85*v**2+323*v-103)/(1+v)**4
    return (105+32*u,105+Fraction(33,200)*(F,G)[i])
rows=[]
for i,style in enumerate(["ice,line width=1.1pt","gold,line width=1.0pt"]):
    rows.append("\\draw["+style+"] plot coordinates {")
    for n in range(-244,245):
        x,y=point(Fraction(n,100),i)
        rows.append(f" ({float(x):.6f},{float(y):.6f})")
    rows.append("};")
target=(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/"book"/"profiles.tex")
target.write_text("\n".join(rows)+"\n",encoding="ascii",newline="\n")
