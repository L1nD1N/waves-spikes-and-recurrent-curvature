"""Draw the manuscript's finite-cut diagnostic as a vector graphic."""
from math import log10, sqrt
from pathlib import Path
import json
import numpy as np
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from scipy.integrate import solve_ivp
from transport import history

root = Path(__file__).resolve().parents[1]
samples = json.loads((root / "evidence/transport.json").read_text())
cuts = samples["times"]
n0 = samples["wall"][0]
y0 = [-1, 1.25, .50, .22 / (2*n0), n0, .22, 0, 0]
t = np.linspace(0, cuts[-1], 600)
h = solve_ivp(history, (0, cuts[-1]), y0, t_eval=t, method="DOP853",
              rtol=3e-13, atol=2e-15, max_step=.025)
assert h.success and abs(h.y[4,-1]-samples["wall"][-1]) < 1e-10
pdf = canvas.Canvas(str(root / "paper/cuts.pdf"), pagesize=(492,180),
                    invariant=1, pageCompression=1)
pdf.setTitle("Two transfers along one interior solution")
pdf.setAuthor("L1nD1N and OpenAI Codex (AI co-author)")
ink, blue, warm, grid = map(HexColor, ("#123449","#087678","#A14421","#CBD5D9"))

def label(x, y, string, align="left", size=9, bold=False, color=ink):
    pdf.setFillColor(color)
    pdf.setFont("Helvetica-Bold" if bold else "Helvetica", size)
    {"left":pdf.drawString, "center":pdf.drawCentredString,
     "right":pdf.drawRightString}[align](x, y, string)

def line(x,y,z,w,clr=grid,width=.6,dash=()):
    pdf.setStrokeColor(clr)
    pdf.setLineWidth(width)
    pdf.setDash(dash)
    pdf.line(x,y,z,w)
    pdf.setDash([])

label(1,168,"A    Signed curvature across two passages",size=10,bold=True)
label(258,168,"B    Four singular values at the last cut",size=10,bold=True)
X = lambda s: 27+s*201/cuts[-1]
Y = lambda n: 91+53*n
for n in (-1,-.5,0,.5,1):
    label(22,Y(n)-3, str(n),"right",size=8.5)
    line(27,Y(n),228,Y(n),ink if n==0 else grid,.65)
for i,c in enumerate(cuts):
    line(X(c),38,X(c),144,grid,.85,(3,1.3))
    label(X(c),24,f"{c:.3f}" if i else "0","center")
p=pdf.beginPath()
p.moveTo(X(t[0]),Y(h.y[4,0]))
for a,b in zip(t[1:],h.y[4,1:]):
    p.lineTo(X(a),Y(b))
pdf.setStrokeColor(blue)
pdf.setLineWidth(1.7)
pdf.drawPath(p)
for c,n in zip(cuts,samples["wall"]):
    pdf.setFillColor(warm)
    pdf.circle(X(c),Y(n),2.65,fill=1,stroke=0)
label(128,5,"Hubble time to the past","center",size=9.5)
label(25,150,"n",size=9.5,bold=True,color=blue)
x2 = lambda a: 305+59*a
y2 = lambda s: 91+17.5*log10(s)
for s in (.001,.01,.1,1,10,100,1000):
    label(281,y2(s)-3, f"{s:g}","right",size=8)
    line(286,y2(s),465,y2(s),ink if s==1 else grid,.65)
for i,row in enumerate(r for r in samples["tests"] if r["cut"]==2 and r["k"]>0):
    vals=row["observations"][1]["singular_values"]
    assert abs(np.prod(vals)-row["observations"][1]["formula"])<1e-6
    label(x2(i),24,f'{row["k"]:g}',"center")
    line(x2(i),y2(min(vals)),x2(i),y2(max(vals)),grid,1.35)
    for s in vals:
        pdf.setFillColor(blue if s>1 else warm)
        pdf.circle(x2(i),y2(s),2.5,fill=1,stroke=0)
    if i==2:
        label(x2(i)+7,y2(vals[0])-2.5,f"{vals[0]:.1f}",size=8,color=blue)
        label(x2(i)+7,y2(vals[-1])-2.5,f"{vals[-1]:.5f}",size=8,color=warm)
label(365,5,"Group wave number k","center",size=9.5)
pdf.showPage()
pdf.save()
