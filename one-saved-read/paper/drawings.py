"""Monochrome-safe figures. Geometry is vector art in the PDF."""

from layout import (
    X, W, B, SEA, SUB, INK, RUST, HAIR, LIGHT, PAPER, BYLINE, TITLE, SUBTITLE,
    REPO, put, line, arrow, disk,
)


def front(c, y):
    # Three points of a span.
    for dx in [0, 24]:
        line(c,X+3+dx,y+11,X+15,y+1,SEA,1.25)
    for dx,dy in [(3,11),(27,11),(15,1)]:
        disk(c,X+dx,y+dy,2.75,SEA)
    put(c,X+41,y+10,"Coproduct Research","Label",12,SEA,url=REPO)
    put(c,W-X,y+10,"December 2026","Sans",11,SUB,"r")
    line(c,X,y+23,W-X,y+23)
    put(c,X-1,y+87,TITLE,"Strong",48)
    put(c,X,y+119,SUBTITLE,"Sans",18,SUB)
    put(c,X,y+155,BYLINE,"Label",13)
    line(c,X,y+175,W-X,y+175)


def marks(c,x,y,letters,alert=False):
    for j,a in enumerate(letters):
        col = RUST if j == 3 and alert else SEA
        px = x+33*j
        disk(c,px,y,11.25,PAPER,col)
        put(c,px,y+3.8,a,"Label",11.5,col,"c")
    if len(letters) == 4:
        line(c,x+82.5,y-15,x+82.5,y+15,HAIR)


def fourth(c,y):
    xx, yy = X+39, X+305
    a, b, merged = y+18, y+117, y+72
    marks(c,xx,a,"ABC")
    marks(c,yy,a,"ABCA",True)
    marks(c,xx,b,"ABB")
    marks(c,yy,merged,"ABBA",True)
    marks(c,yy,b,"ABBB",True)
    for q in [a,b]:
        arrow(c,xx+90,q,yy-24,q,INK)
        put(c,(xx+66+yy)/2,q-8,"Add a fourth output","Label",10.3,INK,"c")
    arrow(c,xx+33,a+19,xx+33,b-19,SUB)
    put(c,xx+43,(a+b)/2+3,"Merge C into B","Sans",10.5,SUB)
    arrow(c,yy+50,a+16,yy+50,merged-16,SUB)
    put(c,yy+39,(a+merged)/2+3,"Merge C into B","Sans",10.5,SUB,"r")
    put(c,yy+99,(b+merged)/2+4,"≠","Text",13,RUST,"c")


def two(c,y):
    put(c,X,y+11,"Handle","Label",10.4,SEA)
    put(c,X+153,y+11,"Slot 0","Label",10.4,SEA,"c")
    put(c,X+303,y+11,"Slot 1","Label",10.4,SEA,"c")
    put(c,W-X,y+11,"Decision","Label",10.4,SEA,"r")
    top = y+35
    put(c,X,top+4,"One class","Sans",11.2)
    arrow(c,X+56,top,X+127,top)
    for dx in [153,303]:
        disk(c,X+dx,top,11,PAPER,INK)
        put(c,X+dx,top+3.9,"0" if dx==153 else "1","Label",11.4,INK,"c")
        arrow(c,X+dx+15,top,X+dx+(134 if dx==153 else 116),top,SEA)
        put(c,X+dx+74,top-6,"Pass","Label",10.2,SEA,"c")
        arrow(c,X+dx,top+16,X+dx,top+44,RUST)
        put(c,X+dx+6,top+32,"Fail","Sans",10.2,RUST)
        put(c,X+dx,top+59,"Refuse","Label",11.3,RUST,"c")
        put(c,X+dx,top+74,"25 work" if dx==153 else "47 work","Sans",10.5,SUB,"c")
    put(c,W-X,top+4,"Accept","Label",11.3,SEA,"r")
    put(c,W-X,top+21,"47 work","Sans",10.5,SUB,"r")
def deadlines(c,y):
    start, dx = X+147, 30
    rows = [("Cluster via cloud",5),("Application",9),("Proxy header",6)]
    for tick in range(3,11):
        x = start+(tick-3)*dx
        line(c,x,y+20,x,y+94,LIGHT,.9)
        put(c,x,y+11,str(tick),"Label",10.2,SUB,"c")
    put(c,X,y+11,"Source tick","Label",10.4,SUB)
    put(c,W-X,y+11,"First closed","Label",10.4,SUB,"r")
    line(c,start,y+19,start,y+94,RUST,1.1)
    for i,(name,closed) in enumerate(rows):
        ym = y+32+25*i
        put(c,X,ym+3.5,name,"Label",11,INK)
        x = start+(closed-3)*dx
        line(c,start,ym,x,ym,SEA,2.2)
        for t in range(3,closed):
            disk(c,start+(t-3)*dx,ym,3.1,SEA)
        disk(c,x,ym,3.8,PAPER,SEA)
        put(c,W-X,ym+3.5,str(closed),"Label",11,INK,"r")
def square(c,y):
    left,right = X+75,X+292
    for ym,a,b,top in [(y+16,"Private X","Private Y",True),(y+93,"Reports X","Reports Y",False)]:
        put(c,left,ym,a,"Label",12.5,INK,"c")
        put(c,right,ym,b,"Label",12.5,INK,"c")
        arrow(c,left+38,ym-4,right-38,ym-4)
        title = "Private program" if top else "Public program"
        put(c,(left+right)/2,ym-10 if top else ym+11,title,"Label",10.5,SEA,"c")
    for x,off,side in [(left,10,"l"),(right,-10,"r")]:
        arrow(c,x,y+25,x,y+76,SUB)
        put(c,x+off,y+54,"Report","Sans",10.5,SUB,side)
    put(c,W-X,y+46,"Both paths give","Label",11.4,INK,"r")
    put(c,W-X,y+61,"the same report.","Label",11.4,INK,"r")


def verdicts(c,y):
    x = X+68
    put(c,X,y+14,"Private","Label",11,SUB)
    put(c,X,y+86,"Public","Label",11,SUB)
    for i,(s,t) in enumerate([("i, pass","Matches both"),("i, fail","Public match only"),("j, pass","Matches neither")]):
        px = x+58+133*i
        q = x+124.5 if i < 2 else px
        put(c,px,y+13,s,"Label",12,SEA if i == 0 else INK,"c")
        arrow(c,px,y+20,q,y+70,SUB)
        put(c,px,y+112,t,"Label",10.6,SEA if i == 0 else SUB,"c")
    put(c,x+124.5,y+86,"One handle","Label",11.5,SEA,"c")
    put(c,x+324,y+86,"Another handle","Label",11.5,INK,"c")
    line(c,x-3,y+95,W-X,y+95,LIGHT)
def ca1(c, y):
    columns = [
        (0,91,"67 65 1","CA1 header"),
        (91,147,"2","Slots"),
        (147,286,"0 2 1 1","Route by live offer"),
        (286,375,"2 0 1","Row 0"),
        (375,464,"2 0 1","Row 1"),
    ]
    for i,(left,right,data,key) in enumerate(columns):
        mid = X+(left+right)/2
        color = SEA if i == 2 else INK
        line(c,X+left+2,y+25,X+right-2,y+25,color,1.1)
        put(c,mid,y+17,data,"Code",13.5,color,"c")
        put(c,mid,y+42,key,"Label",11,color,"c")
    for i,(live,route) in enumerate([("00","refuse"),("01","copy"),("10","share"),("11","share")]):
        cx = X+42+i*118
        put(c,cx-5,y+77,live,"Code",11,SEA,"r")
        put(c,cx+4,y+77,route,"Sans",12,INK)
    for x1,x2 in [(X+148,X+17),(X+284,W-X-32)]:
        line(c,x1,y+49,x1,y+54,SEA)
        line(c,x1,y+54,x2,y+54,SEA)
        line(c,x2,y+54,x2,y+61,SEA)
def cuts(c,y):
    # Trace of a successful two-word private copy for word 1.
    items = [
        ("31","claim"),("32","gen"),("33","index"),("34","value"),
        ("37","read 0"),("38","copy 0"),("41","read 1"),("42","copy 1"),
        ("47","edit 1"),("54","seal"),
    ]
    step = (B-44)/9
    for i,(pc,label) in enumerate(items):
        cx = X+22+i*step
        read = label.startswith("read")
        color = RUST if i == 0 else SEA if i == 9 else INK
        if i < 9:
            line(c,cx,y+35,cx+step,y+35,HAIR,1)
        put(c,cx,y+18,pc,"Code",10.25,color,"c")
        disk(c,cx,y+35,4,PAPER if read else color,color)
        put(c,cx,y+57,label,"Label",10.8,color,"c")
    for x1,x2 in [(X+22,X+22+8*step),(X+22+8*step,W-X-22)]:
        line(c,x1,y+66,x1,y+72,RUST)
        line(c,x1,y+72,x2,y+72,RUST)
    disk(c,W-X-22,y+72,2.6,PAPER,RUST)
    put(c,X+22,y+88,"Debit held until the seal","Label",10.8,RUST)
def palette(c,y):
    # Hasse diagram. Arrowheads show restriction.
    nodes = {
        "T": (X+93, y+11), "A": (X+45,y+60),
        "B": (X+141,y+60), "P": (X+93,y+109),
    }
    for a,b in [("T","A"),("T","B"),("A","P"),("B","P")]:
        x0,y0 = nodes[a]
        x1,y1 = nodes[b]
        arrow(c,x0+(x1-x0)*.23,y0+11,x1-(x1-x0)*.25,y1-12,HAIR,1.15)
    for symbol,(cx,cy) in nodes.items():
        disk(c,cx,cy,10,SEA if symbol in ["T","P"] else INK)
        put(c,cx,cy+3.6,symbol,"Label",11,PAPER,"c")
    for i,(name,counts) in enumerate([("T",4),("A",2),("B",2),("P",1)]):
        cy = y+15+i*30
        put(c,X+214,cy,name,"Label",11.2,INK)
        disk(c,X+254,cy-4,4.25,PAPER,SUB)
        groups = {"P":[0],"A":[0,1],"B":[0,2],"T":[0,1,2,3]}[name]
        for g in groups:
            x0 = X+277+g*39
            disk(c,x0,cy-4,4.25,SEA)
            disk(c,x0+13,cy-4,4.25,RUST)
        put(c,W-X-6,cy,str(1+2*counts),"Code",11,INK,"r")
def switch(c,y):
    items = [
        (X+52, y+23, "abc"), (W-X-52,y+23,"acb"),
        (X+52, y+88, "aba"), (W-X-52,y+88,"aab"),
    ]
    for i,(cx,cy,s) in enumerate(items):
        for j,letter in enumerate(s):
            pos = cx+(j-1)*26
            color = RUST if i > 1 and j > 0 else INK
            disk(c,pos,cy-2,10.8,color)
            put(c,pos,cy+2,letter,"Label",13,PAPER,"c")
    for yy in [y+21,y+86]:
        arrow(c,X+103,yy,W-X-103,yy)
        put(c,W/2,yy-8,"Switch","Label",11,SEA,"c")
    for i,x in enumerate([X+52,W-X-52]):
        arrow(c,x,y+38,x,y+69)
        put(c,x+(11 if i==0 else -11),y+57,"Merge","Label",11,SEA,"l" if i==0 else "r")
    put(c,W/2,y+57,"Equal counts, different order","Label",11,RUST,"c")
