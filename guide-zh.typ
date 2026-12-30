#set document(author:"grosslynne397-ai",title:"角点上消失扰动的平方和证书次数",description:"Baldi–Kočvara 问题 13 与余正二次型的双参数推广")
#set page(paper:"a4",margin:(x:23mm,top:22mm,bottom:22mm),header:context {if counter(page).get().first()>1 {set text(size:9pt,fill:rgb("#335669"))
[角点上的平方和证书 #h(1fr) 中文研究说明]
line(length:100%,stroke:.55pt+rgb("#95b6c0"))}}, footer:[#set text(size:9pt,fill:rgb("#335669"));2026 年 12 月 30 日 · CC BY 4.0 #h(1fr) #context counter(page).display()])
#set text(font:("Libertinus Serif","Noto Serif SC","SimSun"),lang:"zh",size:12.2pt,fill:rgb("#172129"))
#show math.equation: set text(font:"New Computer Modern Math")
#show math.equation.where(block:true): set block(above:.64em,below:.64em)
#set par(leading:.97em,spacing:.97em,justify:true)
#let teal=rgb("#154c60")
#show heading.where(level:1): it => block(above:.65em,below:.5em)[#text(font:("Libertinus Serif","Microsoft YaHei","SimHei"),fill:teal,size:16pt,weight:"bold",it.body)]
#show heading.where(level:2): it => block(above:.78em,below:.44em)[#text(font:("Libertinus Serif","Microsoft YaHei","SimHei"),size:12.5pt,weight:"bold",it.body)]
#show link: set text(fill:teal)
#show raw: set text(font: ("Consolas","DejaVu Sans Mono"), size:.89em)
#let boxit(it)=block(width:100%,fill:rgb("#eef6f6"),inset:10pt,radius:3pt,above:.8em,below:.8em,it)
#text(size:9.7pt,weight:"bold",fill:teal)[多项式优化　/　实代数几何　/　Lean 4]
#v(3pt)
#text(font:("Microsoft YaHei","SimHei"),size:21pt,weight:"bold")[角点上消失扰动的平方和证书次数]\
#text(size:12pt,fill:teal)[Baldi–Kočvara 问题 13 及其高维推广　·　未经同行评审]\
#text(size:10.2pt)[#link("https://github.com/grosslynne397-ai/putinar-corner-degrees")[grosslynne397-ai] 指导选题与发布　·　OpenAI Codex 执行研究和形式化]
= 1　我们证明了什么
考虑四分之一单位圆盘 $K={ (x,y): x,y>=0, x^2+y^2<=1 }$ 上的多项式
$ f_epsilon=x y+x^3+y^3+epsilon(x+y), quad 0<epsilon<=1. $
它在 $K$ 上的非负性一眼可见。难点在于用特定格式写出这个事实。要求存在四个实系数多项式的有限平方和 $sigma_0,sigma_1,sigma_2,sigma_3$，使下面的等式在整个平面上恒成立。
$ f_epsilon=sigma_0+x sigma_1+y sigma_2+(1-x^2-y^2)sigma_3. $
右边每一项在可行域内都非负，因此这是可核查的证明。把四项各自的总次数取最大，再在所有表示中取最小，记为 $d(epsilon)$。这个数控制相应半正定松弛的规模。

#boxit[
*已由 Lean 核验的结论*　对每个 $0<epsilon<=1$，最低次数存在，且
$ 1/(3200 sqrt(epsilon)) < d(epsilon) <= 4/sqrt(epsilon). $
所以 $d(epsilon)=Theta(epsilon^(-1/2))$。当 $epsilon=0$ 时，任何有限次数都不可能给出这种表示。]

#link("https://arxiv.org/pdf/2612.07255v1#page=8")[Baldi 与 Kočvara 的原文]第 8 页给出了问题 13 的预测指数。根据原文第 23 页算出的条件数 $kappa_("BHC")=(3+2epsilon)/epsilon$，上述结果也给出 $d(epsilon)=Theta(sqrt(kappa_("BHC")))$。这是对该具体族的回答。表 13 给出的松弛阶数经验公式含有更精细的常数，本稿没有证明它。

== 这篇稿件与已有工作的距离
#link("https://github.com/kpcpark/putinar-degree-bounds")[Lee 的定理 3B] 已给出正确阶的上界，其文档把匹配下界列为待证。#link("https://hexagonmath.org/pdf/2612.06950v1#page=37")[Ganz 的命题 12.4–12.5] 已研究去掉三次项的近邻问题。增加两个正三次项很容易保留上界，下界则要排除它们让证书显著变短的可能。我们给出直接证明并完成形式化。

更有研究价值的问题是，若把 $x y$ 换成任意维数的余正二次型，并允许选用部分约束乘积，何时最低次数仍会发散？英文手稿定理 1 给出一个判据和精确增长阶。高维主定理和第 3 页的五维实例均已通过 Lean 核验，详见第 3 至 4 页。

#pagebreak()
= 2　原题的两条证明线
== 下界靠三条直线
设有次数为 $n$ 的证书。把原点处严格为正的生成元对应的部分合并成 $H=sigma_0+(1-x^2-y^2)sigma_3$。原点处 $f_epsilon=0$，所以这两组平方中的每个多项式都在原点消失。于是
$ a(s)=H(s,0)/s^2, quad b(s)=H(0,s)/s^2, quad c(s)=H(s,s)/s^2 $
都能约掉分母。$H$ 的二次部分是线性形式的平方和。由 $(u+v)^2<=2u^2+2v^2$ 得 $c(0)<=2a(0)+2b(0)$。

在 $0<s<=1/100$ 上，两条坐标轴和正对角线给出
$ 0<=a(s),b(s)<=s+epsilon/s, quad 0<=c(s)<=1+2s+2epsilon/s. $
在负对角线上，另外两项 $s sigma_1(s,s)$ 和 $s sigma_2(s,s)$ 都非正，所以
$ c(s)>=1+2s+2epsilon/s quad (s<0). $
如果 $n$ 过小，这两边的要求会矛盾。次数至多为 $n$ 的多项式从区间 $[u,v]$ 向左外推不超过 $(v-u)/(8n^2)$ 时，绝对值至多变成区间上界的两倍。这是切比雪夫极值性质的推论。

具体取 $h=1/(10000 n^2)$，假设 $epsilon<=h/1024$。从 $[h,1/100]$ 外推至零可得 $a(0),b(0)<=1/32$，故 $c(0)<=1/8$，同时 $abs(c(0))<=4$。再把差商 $(c(s)-c(0))/s$ 外推到 $-h/32$，便得到 $c(-h/32)<=1/2$。负对角线却要求它大于 $1/2$。这就给出了第 1 页的下界。

== 上界靠倍增恒等式
令 $t=x+y$，从 $D=1$ 和 $(T,P,W,U)=(1-t,1,0,1)$ 起步。每次把 $D$ 翻倍，同时把四个多项式更新为
$ (2 T^2-1, P(1+T)/2, W+D^2 P^2/2, 2 T U). $
这样 $W$ 总是平方和，而且 $1-T=D^2 t P$、$1-P=t W$、$1-T^2=t(2-t)U^2$ 恒成立。令 $A=D P$、$b=T/(4D)$，展开就有
$ x y + t b^2=x(A y+b)^2+y(A x+b)^2+W(x y^2+y x^2). $
余项 $t(epsilon-b^2)$ 等于 $(epsilon-1/(16D^2))t+(2-t)(t U)^2/(16D^2)$。利用 $2(2-t)=(1-x)^2+(1-y)^2+1-x^2-y^2+1$，取适当的二次幂即可把总次数控制在 $4/sqrt(epsilon)$ 内。

#pagebreak()
= 3　高维推广与已有定理的分界
设 $g_1,...,g_k$ 在同一可行点 $p$ 为零，梯度线性无关，其余辅助约束在这里严格为正。二次模满足阿基米德条件，即某个 $N-norm(z)^2$ 已有证书。除了单个约束，可以再允许指定的无重复因子乘积，把允许的二元乘积的指标对记为 $E$。

给定实对称矩阵 $A$，若所有逐坐标非负的 $v$ 都满足 $v^top A v>=0$，就称 $A$ 余正。研究目标是
$ g^top A g+epsilon sum_i g_i+delta, quad epsilon,delta>=0. $

#boxit[
*英文定理 1 的两种情形*　考察能否写成
$ v^top A v=v^top B v+sum_({i,j} in E) c_(i j) v_i v_j, quad B ⪰ 0, quad c_(i j)>=0. $
若能，证书次数有固定上界。若不能，无扰动时不存在证书，双参数向零趋近时的最低次数为
$ Theta(min{epsilon^(-1/2),delta^(-1/4)}). $
有一个参数等于零时，取另一个参数给出的阶。两个扰动的作用在 $delta$ 与 $epsilon^2$ 同阶时发生转换。]

#link("https://hexagonmath.org/pdf/2612.06950v1#page=36")[Ganz 命题 12.2] 给出了固定表示的判据和常数扰动下界。其匹配上界要求把 $E$ 换成全部指标对之后，上面的分解能够成立。本稿通过把一般余正型先放到标准单纯形上，再转化扰动，移除了这一附加条件。双参数速率在单个乘积上的特例已见于该文式 (12.3)。

== 为什么这项放宽确实增加了内容
取五维单纯形 $z_i>=0, T=sum_i z_i<=1$，令 $z_6=z_1$。经典的 Horn 型二次式为
$ q(z)=T^2-4 sum_(i=1)^5 z_i z_(i+1). $
固定总质量，让相邻乘积和最大，并选非零坐标最少的最大点。若两个不相邻坐标都为正，把二者总和全部集中到其中之一，至少有一个选择不降低目标。这与最小支撑矛盾。故至多两个相邻坐标非零，相邻乘积和至多为 $T^2/4$。

即使允许所有指标对，分解仍不成立。五个向量 $e_i+e_(i+1)$ 都使 $q$ 为零，半正定部分必须消灭这五个向量。奇圈使这些向量张成整个空间，迫使 $B=0$，但原式仍有负交叉系数。本稿的速率覆盖此例，也覆盖加上 $T^3$ 后只有孤立零点的情形。

*定量检验。* 五维例子的 6 个原始约束给出 64 个平方自由乘积，含空积。Lean 还验证了明确的分离界。若半正定矩阵 $B$ 的每个条目都不超过 Horn 矩阵对应条目加 $r$，则 $r>=3/49$。把向量 $(3,3,2,-1,0)$ 的五个循环移位代入半正定不等式并相加，便得到 $0<=-15+245r$。
#pagebreak()
= 4　推广证明的关键与可复核范围
== 如何把常数扰动换成在角点消失的扰动
设 $u_i$ 是缩放后的约束，$t=sum_i u_i$ 且 $1-t$ 已有证书。若 $f$ 属于这些约束生成的理想的平方，则存在与次数无关的 $C$，使 $C S plus.minus f$ 都有证书，其中 $S=sum_i u_i^2$。令 $a=1/N^2$，使用一元多项式
$ F(t)=(1-T_(N) (1-2t))/(2N^2 t), quad r=1-F^2, quad H=2F^2+F^4, quad B=a t+t^3/(4a). $
这里 $T_N$ 是第一类切比雪夫多项式，$F(0)=1$。把已知证书 $f+a^2$ 乘以 $r^2$ 可消除角点处的常数。关键是把随之损失的部分也写回二次模。
$ f+epsilon t &=r^2 (f+a^2)+2F^2 (C S+f)+F^4 (C S-f) \
 &quad +C H(B-S)+(epsilon t-a^2 r^2-C H B). $
英文稿式 (10) 给出 $B-S$ 的显式证书。最后的括号是 $[0,1]$ 上的一元多项式，$epsilon>=(4+15C/4)a$ 时非负。新增次数只有 $O(N)$。正式证明调用 #link("https://arxiv.org/pdf/2610.24638#page=7")[Blomenhofer 等人的定理 2.10]。把立方体变量代换成 $2u_i-1$，单个生成元 $1-(2u_i-1)^2$ 可由 $u_i$ 和 $1-u_i$ 的固定证书表示。

== 为什么更低次数不够
英文定理 2 从角点向可行域内部取有限条射线。对每一组平方根组成的向量用差商外推，控制它们在零点的导数。若次数 $d$ 过小，目标的二次项就会任意接近一个由半正定型与允许的二元乘积生成的闭锥。这与分解失败时的正距离矛盾。全部细节见英文稿第 3 至 4 页。

== 核验边界与复现入口
- *任意维数的主定理*　#raw("HD.productDichotomy") 对任意选定的有限乘积族给出完整分类。#raw("HD.generalObstruction") 与 #raw("HD.idealTransfer") 分别给出一般下界和从常数扰动到线性扰动的转化。
- *具体应用*　#raw("HD.hornRate") 核验五阶例子，#raw("HD.simplexPolynomial") 覆盖单纯形上的非齐次推广。原题为 #raw("P13.problem13")。只使用 Lean 标准公理。
- *纸笔补充*　原文条件数的推导、英文稿第 6 节的偶数次数改进，以及单边扰动的反例没有作为独立 Lean 结论。有限符号测试只复算恒等式。
- *学术评价*　论文的核心推广已完成机器核验。优先权与期刊评价仍需同行复核。#link("https://github.com/grosslynne397-ai/putinar-corner-degrees")[公开仓库]包含源码、许可、核验记录和文献说明。
