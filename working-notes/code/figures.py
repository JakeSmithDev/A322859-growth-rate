"""Generate the mathematical figures for the manuscript with ReportLab.
No empirical fit is used for either of the two horizontal limit lines.
"""
import argparse
import math
from pathlib import Path
import numpy as np
from numpy.polynomial.chebyshev import chebval
import json
from PIL import Image
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.utils import ImageReader

ROOT=Path(__file__).resolve().parents[1]
ink='#152F40'
teal='#006D70'
rust='#AD471D'
muted='#455F6D'
light='#DBE5E6'
pale='#D7EDEA'
black='#14242D'
class Chart:
    def __init__(self,file,w=470,h=197):
        self.c=Canvas(str(file),pagesize=(w,h),invariant=1,pageCompression=1)
    def text(self,x,y,s,size=8,co=muted,bold=False,anchor='l'):
        c=self.c
        c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
        c.setFillColor(HexColor(co))
        {'l':c.drawString,'c':c.drawCentredString,'r':c.drawRightString}[anchor](x,y,s)
    def line(self,x0,y0,x1,y1,co=light,weight=.5,dash=None):
        self.path([(x0,y0),(x1,y1)],co,weight,dash)
    def path(self,pts,co=teal,weight=1.3,dash=None,fill=None):
        c=self.c
        c.saveState()
        p=c.beginPath()
        p.moveTo(*pts[0])
        for pt in pts[1:]:p.lineTo(*pt)
        if fill:
            c.setFillColor(HexColor(fill))
            p.close()
        c.setStrokeColor(HexColor(co))
        c.setLineWidth(weight)
        if dash:c.setDash(dash)
        c.drawPath(p,stroke=int(weight>0),fill=int(bool(fill)))
        c.restoreState()
    def save(self):
        self.c.showPage()
        self.c.save()

def colors(a):
    stops=[.68,.84,1,1.15,1.28]
    palette=np.array([[20,82,119],[68,155,167],[248,246,232],[228,153,89],[163,53,26]])
    return np.stack([np.interp(a,stops,x) for x in palette.T],axis=-1).round().astype(np.uint8)

def profile(where):
    data=json.loads((ROOT/'data/refined.json').read_text(encoding='ascii'))
    def val(name,r):
        return chebval(2*r-1,[x/data['den'] for x in data[name]])
    def H(s):
        t=np.minimum(s,1-s)
        return np.where(t<0,val('L',np.clip(t+1,0,1)),val('M',np.clip(t,0,1)))
    x=np.linspace(0,1,601)
    A=val('A',x)
    B=val('B',2*np.minimum(x,1-x))
    y=x[::-1,None]
    g=A*B[::-1,None]*H(2*y-x)
    s=np.linspace(-1,2,1201)
    f=1-H(s)
    print('profile: x,y grid 601 by 601, score grid 1201')
    print('g range %.12f %.12f, maximum f %.12f'%(g.min(),g.max(),f.max()))
    print('selected scores and density')
    for j in range(0,len(s),100):print('%.2f %.12f'%(s[j],f[j]))
    pl=Chart(where/'profile.pdf',470,202)
    pl.text(0,190,'Density on the board',10,ink,True)
    pl.text(204,190,'Fraction of scores occupied',10,ink,True)
    base=37
    left=21
    side=141
    pl.c.drawImage(ImageReader(Image.fromarray(colors(g))),left,base,side,side)
    for t in [0,.5,1]:
        pl.text(left+side*t,base-10,'%g'%t,7.5,muted,False,'c')
        pl.text(left-5,base+side*t-2.5,'%g'%t,7.5,muted,False,'r')
    pl.text(left+side+6,base-10,'x',8,ink,True)
    pl.text(left-5,base+side-16,'y',8,ink,True,'r')
    pl.c.drawImage(ImageReader(Image.fromarray(colors(np.linspace(.68,1.28,601)[None,:]))),left,11,side,6)
    for t in [.68,1.,1.28]:
        a=left+side*(t-.68)/.6
        pl.text(a,1,'%.2f'%t if t!=1 else '1',7,muted,False,'c')
    X=lambda t:228+230*(t+1)/3
    Y=lambda t:base+side*t/.55
    pts=[(X(u),Y(v)) for u,v in zip(s,f)]
    pl.path(pts,weight=0,fill=pale)
    for i in range(6):
        h=i/10
        pl.line(X(-1),Y(h),X(2),Y(h),muted if not i else '#B0C9CA',.55 if not i else .32)
        pl.text(X(-1)-6,Y(h)-2.5,'%g'%h,7.5,muted,False,'r')
    for t in [-1,-.5,0,.5,1,1.5,2]:
        if t in [0,1]:pl.line(X(t),Y(0),X(t),Y(.5),'#BED2D2',.4,[2.5,2.5])
        pl.text(X(t),base-10,'%g'%t,7.5,muted,False,'c')
    pl.text(X(2)+8,base-10,'s',8,ink,True)
    pl.path([(X(t),Y(q)) for t,q in [(-1,0),(0,.5),(1,.5),(2,0)]],rust,1.05,[3,2])
    pl.path(pts,teal,1.55)
    pl.line(X(-1),10,X(-1)+17,10,teal,1.5)
    pl.text(X(-1)+21,7.3,'Optimized board',8,teal,True)
    pl.line(X(-1)+111,10,X(-1)+128,10,rust,1.15,[3,2])
    pl.text(X(-1)+132,7.3,'Uniform board',8,rust,True)
    pl.save()

def ratios(where,file):
    V=-.24246647412162691444
    C=1.5822730953188545365
    Delta=.1817179516354267
    counts=dict(tuple(map(int,r.split())) for r in file.read_text(encoding='ascii').splitlines() if r)
    top=max(counts)
    pl=Chart(where/'ratios.pdf',470,169)
    for side in range(2):
        x0=28+242*side
        wd=194
        lo,hi,ticks,limit,name=(1.52,1.59,[1.53,1.54,1.55,1.56,1.57,1.58],C,'Scaled probability') if not side else (
                .16,.23,[.17,.18,.19,.20,.21,.22],Delta,'Alternating ratio, scaled by n')
        X=lambda n:x0+wd*(n-9)/(top-9)
        Y=lambda q:31+108*(q-lo)/(hi-lo)
        pl.text(x0-25,157,name,10,ink,True)
        for t in ticks:
            pl.line(x0,Y(t),x0+wd,Y(t),light,.45)
            pl.text(x0-4,Y(t)-2.5,'%.2f'%t,7.5,muted,False,'r')
        for n in range(12,top+1,4):
            pl.text(X(n),19,str(n),7.5,muted,False,'c')
            pl.line(X(n),31,X(n),28,'#8FA5AB')
        pl.text(x0+wd+6,19,'n',8,ink,True)
        pl.line(x0,31,x0+wd,31,'#8FA5AB')
        pl.line(x0,Y(limit),x0+wd,Y(limit),ink,.9,[3,2])
        if side:pl.text(x0+wd,Y(limit)+3,'Limit 0.181718',7,ink,True,'r')
        else:pl.text(x0+wd,Y(limit)+3,'Limit 1.582273',7,ink,True,'r')
        for parity,co in enumerate([teal,rust]):
            pts=[]
            for n in range(9,top+1):
                if n%2!=parity:continue
                if side:
                    val=(-1)**n*n*(counts[n]/(counts[n-1]*n*math.exp(V))-1)
                else:
                    val=counts[n]/math.factorial(n)*math.exp(-n*V)
                if not lo<=val<=hi:raise ValueError((n,val))
                pts.append((X(n),Y(val)))
            pl.path(pts,co,1.15)
            pl.c.setFillColor(HexColor(co))
            for x,y in pts:
                if parity:pl.c.rect(x-1.6,y-1.6,3.2,3.2,stroke=0,fill=1)
                else:pl.c.circle(x,y,1.8,stroke=0,fill=1)
    pl.c.setFillColor(HexColor(teal))
    pl.c.circle(158,6,2,stroke=0,fill=1)
    pl.text(165,3,'Even n',8,teal,True)
    pl.c.setFillColor(HexColor(rust))
    pl.c.rect(215,4,3.7,3.7,stroke=0,fill=1)
    pl.text(224,3,'Odd n',8,rust,True)
    pl.line(269,6,284,6,ink,1,[3,2])
    pl.text(289,3,'Limit',8,ink,True)
    pl.save()
    print('counts used in chart from 9 to',top)

def switch(where):
    # The small completion in the guide. Cell labels are 2*j-i.
    old=[(0,3),(1,2),(3,4),(4,1)]
    new=[(0,0),(1,2),(2,3),(3,4),(4,1)]
    score=lambda x:2*x[1]-x[0]
    for cells in [old,new]:
        if len({i for i,j in cells})!=len(cells) or len({j for i,j in cells})!=len(cells) or len(set(map(score,cells)))!=len(cells):
            raise ArithmeticError('switch')
    if score((2,0))!=score((4,1)):raise ArithmeticError('collision')
    print('replacement example old and new scores',list(map(score,old)),list(map(score,new)))
    pl=Chart(where/'switch.pdf',470,149)
    for left,points,name in [(19,old,'One free row and column'),(311,new,'All rows and columns filled')]:
        pl.text(left-18,139,name,10.5,ink,True)
        x=lambda j:left+23*j
        y=lambda i:100-23*i
        c=pl.c
        if points is old:
            c.setFillColor(HexColor('#F9EADF'))
            c.rect(x(0),y(2),115,23,stroke=0,fill=1)
            c.rect(x(0),y(4),23,115,stroke=0,fill=1)
        for i in range(6):
            pl.line(x(i),y(4),x(i),y(-1),'#9EB4BA',.5)
            pl.line(x(0),y(i-1),x(5),y(i-1),'#9EB4BA',.5)
            if i<5:
                pl.text(x(i)+11.5,y(-1)+4,str(i),7.5,muted,False,'c')
                pl.text(x(0)-7,y(i)+8.5,str(i),7.5,muted,False,'c')
        if points is old:
            pl.line(x(0)+6,y(2)+22,x(1)+17,y(4)+1,rust,.85,[2,2])
            pl.text(x(0)+11.5,y(2)+8.3,'-2',9,rust,True,'c')
        for i,j in points:
            co=rust if (i,j)==(0,3) else teal if (i,j) in [(0,0),(2,3)] else ink
            c.setFillColor(HexColor(co))
            c.circle(x(j)+11.5,y(i)+11.5,8.25,stroke=0,fill=1)
            pl.text(x(j)+11.5,y(i)+8.45,str(score((i,j))),8.5,'#FFFFFF',True,'c')
    pl.text(211,101,'Remove (0, 3)',9,rust,True,'c')
    pl.text(211,85,'Add (0, 0) and (2, 3)',9,teal,True,'c')
    pl.line(157,70,265,70,ink,1.05)
    pl.path([(260,73),(265,70),(260,67)],ink,1.05)
    pl.text(211,47,'Circles show scores.',8.5,muted,False,'c')
    pl.text(211,33,'Rows run down.',8.5,muted,False,'c')
    pl.text(211,19,'Columns run across.',8.5,muted,False,'c')
    pl.save()

def crossing(where):
    n,i,l,k=16,8,4,3
    j=l+k
    a,b=(i,l),(i,j)
    e,f=(i-2*k,l),(i+2*k,j)
    score=lambda p: 2*p[1]-p[0]
    if score(a)!=score(f) or score(b)!=score(e):raise ArithmeticError('cross')
    print('two crossed incidences with n',n,'initial',a,b,'crossed',e,f)
    pl=Chart(where/'crossing.pdf',470,167)
    pl.text(1,156,'A pair of cells in one row',10,ink,True)
    pl.text(252,156,'Rows that allow both reconstructions',10,ink,True)
    pl.text(1,140,'Column 4',8.5,ink,True)
    pl.text(114,140,'Column 7',8.5,ink,True,'c')
    x=lambda j:21+31*(j-4)
    y=lambda i:137-7.9*i
    c=pl.c
    for a0 in [l,j]:pl.line(x(a0),y(0),x(a0),y(15),light,1)
    pl.line(x(l),y(8),x(j),y(8),teal,1.4)
    for a0 in [a,b]:
        pl.line(x(a0[1]),y(a0[0]),x(a0[1]),y(2 if a0==a else 14),muted,.85,[2,2])
    for a0,a1 in [(a,f),(b,e)]:
        pl.line(x(a0[1]),y(a0[0]),x(a1[1]),y(a1[0]),rust,1.1,[3,2])
    for p in [a,b,e,f]:
        co=teal if p in [a,b] else rust
        c.setFillColor(HexColor(co))
        c.circle(x(p[1]),y(p[0]),7.65,stroke=0,fill=1)
        pl.text(x(p[1]),y(p[0])-2.9,str(score(p)),8.6,'#FFFFFF',True,'c')
    for j0 in [2,8,14]:
        if j0==2:pl.line(x(l)+10,y(2),130,y(2),light,.6)
        pl.text(131,y(j0)-2.9,'Row '+str(j0),8.5,ink,True)
        pl.text(166,y(j0)-2.9,{2:'= i - 2k',8:'= i',14:'= i + 2k'}[j0],8.5,muted,False)
    pl.text(1,1,'The numbers in the circles are scores.',8.4,muted)
    X=lambda m:270+m*41
    Y=lambda row:20+7.35*row
    pl.path([(X(0),Y(0)),(X(0),Y(16)),(X(4),Y(8))],weight=0,fill=pale)
    for r in range(0,17,4):
        pl.line(X(0),Y(r),X(4)+4,Y(r),light,.55)
        pl.text(X(0)-6,Y(r)-2.7,str(r),7.6,muted,False,'r')
    pl.line(X(0),Y(0),X(4),Y(8),teal,1.05)
    pl.line(X(0),Y(16),X(4),Y(8),rust,1.05,[3,2])
    for a0 in range(5):
        pl.text(X(a0),7,'%d'%a0,8,muted,False,'c')
        for s in range(2*a0,16-2*a0):
            c.setFillColor(HexColor(teal))
            c.circle(X(a0),Y(s),1.72,stroke=0,fill=1)
        c.setFillColor(HexColor('#FFFFFF'))
        c.setStrokeColor(HexColor(rust))
        c.setLineWidth(.95)
        c.circle(X(a0),Y(16-2*a0),2.2,stroke=1,fill=1)
    c.setStrokeColor(HexColor(ink))
    c.circle(X(k),Y(i),3.95,stroke=1,fill=0)
    pl.text(X(4)+16,7,'k',8,ink,True)
    pl.text(245,Y(16)-2.7,'i',8,ink,True)
    pl.text(X(4),Y(8)+16,'No row',8.2,rust,True,'c')
    pl.text(X(4),Y(8)+6,'at k = 4',8.2,rust,True,'c')
    pl.text(X(2),Y(13)+9,'16 - 2k',8.4,rust,True,'c')
    pl.text(X(2),Y(3)-11,'2k',8.4,teal,True,'c')
    pl.save()

def thirds(where):
    # Examples of the three connected block patterns. First index = row.
    outer=[0,2,16]
    center=sum(outer)//3
    cols=[3]
    for r in outer:cols.append(cols[-1]+(center-r)//2)
    if cols[3]!=cols[0]:raise ArithmeticError('hexagon')
    leg=lambda i:(i*6,3+i*3)
    groups=[
        ('Hexagon',[(q,j) for r,j in zip(outer,cols) for q in (r,center)],outer),
        ('Path V',[(6*(i+b),3+3*b) for i in range(3) for b in range(2)],[0,18]),
        ('Path W',[(leg(i)[0]+6*b,leg(i)[1]) for i in range(3) for b in range(2)],[0,18])]
    pl=Chart(where/'thirds.pdf',470,188)
    score=lambda p:2*p[1]-p[0]
    for index,(title,pts,pins) in enumerate(groups):
        left=3+161*index
        x=lambda col:left+31+(col-3)*(17 if index==0 else (31 if index==1 else 16))
        y=lambda row:145-6.42*row
        pl.text(left,175,title,10,ink,True)
        for key,co,lw,pat in [(lambda p:p[0],teal,1.2,None),
                              (lambda p:p[1],muted,.75,None),
                              (score,rust,1.1,[3,2])]:
            for val in sorted(set(map(key,pts))):
                points=sorted((x(j),y(i)) for i,j in pts if key((i,j))==val)
                if len(points)>1:pl.path(points,co,lw,pat)
        for i in sorted(set(p[0] for p in pts)):
            X=min(x(j) for r,j in pts if r==i)
            pl.line(left+16,y(i),X-9,y(i),light,.6)
            pl.text(left+12,y(i)-2.5,str(i),7.8,rust if i in pins else ink,True,'r')
        for j in sorted(set(p[1] for p in pts)):
            Y=max(y(i) for i,q in pts if j==q)
            pl.line(x(j),157,x(j),Y+9,light,.6)
            pl.text(x(j),160,str(j),7.8,ink,True,'c')
        for i,j in pts:
            pl.c.setFillColor(HexColor(rust if i in pins else teal))
            pl.c.circle(x(j),y(i),7.2,stroke=0,fill=1)
            pl.text(x(j),y(i)-2.65,str(score((i,j))),7.5,'#FFFFFF',True,'c')
        S=list(map(score,pts))
        if sorted(S.count(q) for q in set(S))!=([2,2,2] if index!=2 else [3,3]):
            raise ArithmeticError('multiplicities')
        print(title,'(row,column,score)',[(i,j,score((i,j))) for i,j in pts])
    for x,color,t in [(14,rust,'Row at a pin'),(121,teal,'Other row')]:
        pl.c.setFillColor(HexColor(color))
        pl.c.circle(x,7,3.7,stroke=0,fill=1)
        pl.text(x+8,4.5,t,8.3,color,True)
    pl.line(209,7,230,7,rust,1.1,[3,2])
    pl.text(235,4.5,'Equal score',8.3,muted)
    pl.text(324,4.5,'Circles show the scores.',8.3,muted)
    pl.save()

def penalties(where):
    # Data from positive-weight marginal solves, with both endpoints.
    rows=[line.split() for line in (ROOT/'data/weight-path.txt').read_text().splitlines()]
    pl=Chart(where/'penalties.pdf',470,180)
    for col,left,label,lo,hi,ticks in [
            (3,28,"Mean count per row",0.,.22,[0.,.05,.10,.15,.20]),
            (5,276,"Integrand for the log rate",.16,.36,[.16,.20,.24,.28,.32,.36])]:
        X=lambda x:left+x*185
        Y=lambda y:45+111*(y-lo)/(hi-lo)
        pl.text(left-25,168,label,10.4,ink,True)
        for x in [0,.25,.5,.75,1.]:
            pl.line(X(x),Y(lo),X(x),Y(hi),light,.4)
            pl.text(X(x),34,'%g'%x,7.7,muted,False,'c')
        for y in ticks:
            pl.line(X(0),Y(y),X(1),Y(y),muted if y==lo else '#B0C9CA',.46)
            pl.text(left-4,Y(y)-2.4,'%.2f'%y,7.7,muted,False,'r')
        for stat,co,dash in [('Y',rust,[4,2]),('X',teal,None)]:
            pts=[(X(float(r[1])),Y(float(r[col]))) for r in rows
                 if len(r)==7 and r[0]==stat and '.' in r[1]]
            if len(pts)!=17:raise ValueError('rerun weight_path.py --profile')
            pl.path(pts,co,1.45,dash)
            pl.c.setFillColor(HexColor(co))
            pl.c.circle(*pts[-1],2.2,fill=1,stroke=0)
        pl.text(left+92.5,21,'Weight x',8.2,ink,True,'c')
    pl.line(93,6,112,6,teal,1.45)
    pl.text(119,3.5,'Equal pairs X',8.4,teal,True)
    pl.line(240,6,259,6,rust,1.45,[4,2])
    pl.text(266,3.5,'Excess occurrences Y',8.4,rust,True)
    print('Collision weight paths from data/weight-path.txt, 17 points each')
    pl.save()

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,default=ROOT/'tmp/pdfs')
    p.add_argument('--counts',type=Path,default=ROOT/'data/counts.txt')
    o=p.parse_args()
    o.out.mkdir(exist_ok=True,parents=True)
    switch(o.out)
    crossing(o.out)
    thirds(o.out)
    penalties(o.out)
    profile(o.out)
    ratios(o.out,o.counts)
if __name__=='__main__':main()
