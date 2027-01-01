"""Plot two analytic response laws at m = 3/2."""
from pathlib import Path
import numpy as np
from scipy.special import spherical_jn
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FixedFormatter, NullLocator

base = Path(__file__).resolve().parents[1]
plt.rcParams.update({
    'font.family': 'serif', 'font.serif': ['STIXGeneral'], 'mathtext.fontset': 'stix',
    'font.size': 9, 'text.color': '#163247', 'axes.labelcolor': '#163247',
    'xtick.color':'#344e5c','ytick.color':'#344e5c',
    'pdf.fonttype': 42, 'axes.linewidth': 0.6,
    'axes.spines.top': False,'axes.spines.right': False,
    'axes.edgecolor': '#8396a0',
    'xtick.major.size': 2.7,'ytick.major.size': 2.7, 'axes.titlelocation':'left',
})
fig, (a,b) = plt.subplots(1,2,figsize=(6.12,2.4))
fig.subplots_adjust(left=.065, bottom=.207,right=.973,top=.80,wspace=.265)
teal, burnt, slate = '#006469','#a04422','#718494'
for ax in (a,b):
    ax.set_xscale('log')
    ax.tick_params(pad=3,labelsize=8.5,width=.5)
    ax.xaxis.set_minor_locator(NullLocator())
    ax.grid(which='major',axis='y',color='#d9e3e7',lw=.48)
    ax.set_axisbelow(True)
def ticks(ax,vals,labels):
    ax.xaxis.set_major_locator(FixedLocator(vals))
    ax.xaxis.set_major_formatter(FixedFormatter(labels))
x=np.geomspace(.05,16,1500)
# J_{3/2}(x) / (x^{3/2} j_*) = 3 (sin x - x cos x) / x^3.
p=(3*spherical_jn(1,x)/x)**2
a.set(xlim=(x[0],x[-1]), ylim=(-.06,1.06),yticks=[0,.25,.5,.75,1])
ticks(a,[.05,.2,1,4,16],['0.05','0.2','1','4','16'])
a.plot(x,1-p,color=teal,lw=1.6)
a.plot(x,p,color=burnt,lw=1.5,ls=(0,(4,2)))
a.text(.079,.825,r'$E_m v_4$',color=burnt,fontsize=10)
a.text(.079,.095,r'$v_3$',color=teal,fontsize=10)
a.set_xlabel(r'Incoming argument  $x=\kappa e^L$',labelpad=3)
a.set_title('A   Transfer of the third input',fontsize=10.4,fontweight='bold',pad=8)
u=np.geomspace(.01,100,1500)
b.set(xlim=(u[0],u[-1]), ylim=(-1.12,1.12),yticks=[-1,-.5,0,.5,1])
ticks(b,[.01,.1,1,9,100],['0.01','0.1','1','9','100'])
b.axhline(0,color=slate,lw=.6)
b.plot(u,(u-1)/(1+u),color=teal,lw=1.6)
b.plot(u,(u/9-1)/(1+u),color=burnt,lw=1.5,ls=(0,(4,2)))
for xx,col in [(1,teal),(9,burnt)]:
    b.vlines(xx,-1.12,0,colors=slate,linestyles=':',lw=.7)
    b.plot([xx],[0],marker='o',ms=3.6,mfc=col,markeredgewidth=0)
b.text(.48,.72,'Quadratic',color=teal,fontsize=9)
b.text(21,-.37,'Cubic',color=burnt,fontsize=9,ha='center')
b.set_xlabel(r'Outgoing parameter  $u=(b_o/b_i)c_2\,r^2$',labelpad=3)
b.set_title('B   Curvature response at exit',fontsize=10.4,fontweight='bold',pad=8)
fig.savefig(base/'paper/response.pdf',metadata={'CreationDate':None,'ModDate':None,
    'Title':'Transfer and curvature response at m = 3/2',
    'Author':'L1nD1N and OpenAI Codex (AI co-author)'})
plt.close(fig)
