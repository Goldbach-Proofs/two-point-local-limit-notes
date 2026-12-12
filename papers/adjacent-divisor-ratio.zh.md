# 相邻整数约数个数比的全截点、一致局部极限定理

2026 年 12 月 12 日无条件整合稿。数学推导沿用 12 月 11 日公开的中文稿。正文中的上游源码链接已更新至本次无条件验证采用的版本。

**证明状态**　[无条件 Lean 定理](../lean/TwoPointUnconditional.lean)涵盖主项、绝对误差和中心区间相对误差。四项解析输入均已有证明。约数比的密度常数与素数模型概率的等同性见[常数证明](../lean/TwoPointConstant.lean)。本地验证包括独立导入、公理检查与内核重放。稿件未经人工同行评审。

**四项解析输入**　[完整声明](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/LiteratureInputs.lean)保留原稿的参数范围和量词。[上游汇总文件](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/AllDischargedInputs.lean)给出前两项的最终声明，并导入后两项。下列证明均在同一固定版本上使用。

1. **ModFiveThetaInput。** [无条件模 $5$ 桥接](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/AntBridge/ModFiveThetaBridge.lean) 给出 `modFiveThetaInput_proved`，汇总为 `proved_mod_five_theta_input`。经典纸面来源为 [Koukoulopoulos，定理 12.1](https://doi.org/10.1090/gsm/203)。
2. **ColemanVKPrimeSumInput。** [无条件 Coleman–VK 桥接](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/AntBridge/ColemanVKBridge.lean) 给出 `colemanVKPrimeSumInput_proved`，汇总为 `proved_coleman_vk_input`。解析来源为 [Coleman 定理 2](https://doi.org/10.1112/S0025579300013000) 和 [Tao–Teräväinen §4.1](https://arxiv.org/pdf/2512.01739v2#page=36)。
3. **MRTShortExponentialInput。** [MRT 完整桥接](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/MrtFullBridge.lean) 以社区证明构造 `proved_mrt_short_exp_input`。原始解析来源是含勘误的 [Matomäki–Radziwiłł–Tao 定理 1.7，v3](https://arxiv.org/pdf/1503.05121v3#page=6)。
4. **OpenAI007WordwiseTraceAndCutInput。** [完整桥接](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/Oai007FullBridge.lean) 将逐词迹、删点包络、截断权重 G1–G3 构造为 `proved_oai007_input`。 [OpenAI 007 预印本](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf) 是纸面起点。此处移动参数的完整接口以固定上游 Lean 版本为准。

**历史引文与署名**　原稿由 **lXiaoSel1** 发布。2026 年 12 月 11 日原稿所用 [旧版接口](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/54ddb4109cf324e2c24b20917504e958e889082c/lean/AllScalesEPSElliott/LiteratureInputs.lean#L23-L135)、[模 $5$ 旧条目](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/20ca97e586ad2d25691281efa4ad866297136f83/lean/Conjectures/Erdos/EpsModFiveTheta.lean#L260)及[合并记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9764)、[Coleman–VK 旧条目](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/20ca97e586ad2d25691281efa4ad866297136f83/lean/Conjectures/Erdos/EpsColemanVkPrimeSum.lean#L1255)及[合并记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9767)、[旧版 GRH 依赖](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/20ca97e586ad2d25691281efa4ad866297136f83/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L17)、[三项组合](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/54ddb4109cf324e2c24b20917504e958e889082c/lean/AllScalesEPSElliott/Community/HarvestGlue.lean#L206-L224)及[逐词迹](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9815)、[删点包络](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9799)、[截断权重](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9761)合并记录均作为历史来源保留。旧版 GRH 依赖不属于本版四项构造的证明链。上游 Visio-Vanitas、社区证明作者及 AI 写作和复核分工见 [贡献与 AI 使用说明](../CREDITS.md)。

下文列出可直接用于本证明的高频、联合筛法和素数模型三个解析命题，并给出它们在同一上游提交中的具体位置。

## 定理

记 $\tau(n)=\sum_{d\mid n}1$，$o(t)=t/2^{\nu _2(t)}$（$t$ 为正整数）。设 $a,b$ 是固定的互素正奇数，$U=\log\log X$。存在 $c_{\tau,a/b}>0$，使对所有充分大的实数 $X$ 及所有整数 $m$，
$$
 \frac1X\#\left\{1\le n\le X:\frac{\tau(n+1)}{\tau(n)}
         =2^m\frac ab\right\}
 =c_{\tau,a/b}\,D_U(m)+O_{a,b}(U^{-5/8}),\qquad
 D_U(t)=\frac{e^{-t^2/(4U)}}{2\sqrt{\pi U}}.                      \tag{1}
$$
误差是以整个区间为分母的绝对误差，对 $m$ 一致。$c_{\tau,a/b}$ 正是 $b\,o(\tau(n+1))=a\,o(\tau(n))$ 的自然密度。任取 $0<\delta<1/8$，在 $m^2/(4U)\le (1/8-\delta)\log U$ 的区间内，(1) 的相对误差为 $O_{a,b}(U^{-\delta})$。

## 1. 冻结的解析输入

本节在整数 $N$ 的半开区间 $I_N=[N,2N)\cap\mathbb N$ 上取 $U=\log\log N$，并设
$$
 w=\lfloor U\rfloor,\quad R=U^{1/4},\quad v=U^{1/16},\quad
 z=\lfloor N^{1/v^2}\rfloor .
$$
写 $e(t)=e^{2\pi it}$，$\Omega_A(n)=\sum_{p\in A}\nu_p(n)$，$d_w(n)=\prod_{p\le w}p^{\nu_p(n)}$，以及
$$
 j(n)=(d_w(n),d_w(n+1)),\quad
 \Delta_z(n)=\Omega_{w<p\le z}(n+1)-\Omega_{w<p\le z}(n).
$$
设 $\mu_j$ 为第 2 节素数模型在 $p\le w$ 上给出 $j$ 的概率；$M$ 为独立选取 $w<p\le z$ 上同一局部模型，累加右端减左端的赋值得到的整数分布。

**H.** 有常数 $B,c>0$，对每个充分大的整数 $N$，每个 $1/R\le|\alpha|\le1/2$，每个 $1\le q\le e^{4R}$、$0\le r<q$，以及一切模不超过 1 的乘法函数 $f,g$，若每个 $p>w$ 有 $f(p)=e(\alpha)$，则
$$
 \left|\sum_{\substack{n\in I_N\\n\equiv r\bmod q}} f(n)g(n+1)\right|
       \le BN e^{-c\sqrt U}.
$$
这里仅需对第一个因子规定素数值，没有余类互素条件。此为 stage1_high_frequency_from_stage2 第 227–233 行结论的第二分量，展开 tauProgressionEstimate 第 50–54 行；原上游端点以这四项完整接口为显式输入，本版已分别构造证明。[高频定理](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Stage2Elliott/StageOneHighFrequency.lean#L227-L233)；[余类及归一化的定义](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/LowFrequency/TauArithmeticPhase.lean#L50-L54)

**S.** $S$ 为任意有限组互素、正、$w$-光滑整数对，$G(j,k)$ 为任意在 $S\times\mathbb Z$ 上模不超过 $B_0$ 的复数函数。则
$$
 \left|\frac1N\sum_{\substack{n\in I_N\\j(n)\in S}}G(j(n),\Delta_z(n))
       -\sum_{j\in S}\mu_j\sum_{k\in\mathbb Z}M\{k\}G(j,k)\right|
    \ll B_0 e^{-c v}.                                                \tag{2}
$$
常数对 $S,G$ 一致。tau_joint_band_test 第 79–88 行要求 $8\le v\le \log N/4,\;2\le z\le N^{1/v^2},\;w\le z$，这里对所有足够大的 $N$ 成立。其两个输入 FundamentalSieveLemmaInput、SmoothNumberTailInput 分别有同一提交的 proved_fundamental_sieve_input、proved_smooth_number_tail_input。[联合筛法定理](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/LowFrequency/TauArithmeticJointLaw.lean#L79-L88)；[基本筛桥接](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/FundamentalSieveBridge.lean#L21)；[光滑尾引理](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/SmoothNumberTailProof.lean#L159)

**L.** 对所有充分大的 $N$，$\sup_{k\in\mathbb Z}|M\{k\}-D_U(k)|\ll U^{-1}$。这是 independent_band_local_limit 第 168–174 行，取 total 模式、其大参数及区间参数均为 $N$，$w=\lfloor U\rfloor$。其低素数截点是 $N^{U^{-1/8}}=N^{1/v^2}$，取整不改变所含素数。其输入是同一提交的 proved_mertens_input。第 2 节的 $\mu_j$ 与 S 定理的 smoothPairModelMass 一致，因为每个素数的有符号赋值唯一确定这对互素整数的两个非负赋值。[模型局部极限](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/LowFrequency/PrimeModelScales.lean#L168-L174)；[小素数类质量](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/LowFrequency/SmoothPairSieveModel.lean#L76)；[Mertens 桥接](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/MertensBridge.lean#L22)

## 2. 奇数部分的常数与截断

对每个素数 $p$ 独立选择一对 $(V_{p,0},V_{p,1})$。取 $(0,0)$ 的概率为 $1-2/p$，对每个 $l\ge1$，取 $(l,0)$ 或 $(0,l)$ 的概率各为 $(1-1/p)p^{-l}$。这是连续两个整数在同一个 $p$-进均匀剩余类下的局部分布：当左端或右端恰有赋值 $l$ 时，另一端不被 $p$ 整除。对 $p=2$，$(0,0)$ 的概率为零，公式仍成立。每个边缘满足 $\Pr(V_{p,i}\ge l)=p^{-l}$。令
$$
 O_i=\prod_p o(1+V_{p,i}),\qquad c_{\tau,a/b}=\Pr(bO_1=aO_0).       \tag{3}
$$
两个无穷积几乎必然只有有限个非 1 因子，因为 $\sum_p\Pr(\max_i V_{p,i}\ge2)=\sum_p2p^{-2}<\infty$。要得到正质量，若 $a>1$，在一个奇素数强制 $V_{p,1}=a-1$；若 $b>1$，在另一个奇素数强制 $V_{p,0}=b-1$。其余素数均限制两侧赋值至多 1，此事件的概率是删去至多两项的乘积 $\prod_p(1-2/p^2)>0$，于是 $O_1=a,O_0=b$。取 $a=b=1$ 时无需强制素数。

对有限个 $p$ 将赋值先截在 $K$，中国剩余定理给出原整数上的自然密度正是独立的局部剩余类概率。对固定 $w$，溢出某一 $p\le w$ 的上密度至多 $2\sum_{p\le w}p^{-K}$，令 $K\to\infty$。再放开 $p>w$：对 $n\le X$，含某个 $p>w$ 的平方因子于 $n$ 或 $n+1$ 的个数至多 $2\sum_{p>w}\lfloor(X+1)/p^2\rfloor\ll (X+1)/w$。模型中的同类事件也至多 $2\sum_{p>w}p^{-2}$。其余 $p>w$ 只给 $\tau$ 加入 2 的幂，故对 $w\to\infty$ 得到上述奇数部分事件的自然密度 (3)。用 $\log_2 o(t)$ 模 1 记录奇数标记时，两种奇数比同余当且仅当相等，故 (3) 给出的就是 Tao–Teräväinen 的常数。[Remarks 4.2 和 Definition 1.5](https://arxiv.org/html/2512.01739v2#S4.SS5)

令 $T=e^R,H=U$，取所有互素 $w$-光滑正整数对 $j=(d_0,d_1)$，再作如下筛选：
$$
 d_i\le T,\quad \tau(d_i)\le H\quad(i=0,1),\qquad
 b\,o(\tau(d_1))=a\,o(\tau(d_0)).                                  \tag{4}
$$
记所得集合为 $S$。它至多有 $T^2$ 个元素。

以下截断估计同时用于模型和算术区间。对 $x\in\{n,n+1:n\in I_N\}$ 的任一边缘，以 $1/N$ 归一化的 $\tau(d_w(x))$ 平均至多为
$2\prod_{p\le w}(1-1/p)^{-1}\ll\log w$。因为 $\tau(d_w(x))$ 是 $x$ 的 $w$-光滑因子数，先对 $1\le x\le 2N$ 正项展开，再用 $\lfloor 2N/d\rfloor\le2N/d$。Mertens 素数倒数估计和 $\sum_p p^{-2}<\infty$ 给出所用乘积界。取 $\lambda=1/\log w$。把 $d_w(x)^\lambda$ 写成 $\sum_{d\mid x,\ d\;w\text{-光滑}}h(d)$，其中 $h$ 乘法，$h(p^l)=p^{l\lambda}-p^{(l-1)\lambda}\ge0$。相同平均至多为
$$
 2\prod_{p\le w}\frac{1-1/p}{1-p^{\lambda-1}}\ll1 .
$$
事实上 $p^\lambda-1\ll\lambda\log p$，且充分大的 $w$ 下 $1-p^{\lambda-1}$ 一致有正下界；取对数所得和 $\ll\lambda\sum_{p\le w}(\log p)/p\ll1$，最后一步是切比雪夫界 $\sum_{p\le t}\log p\ll t$ 的分部求和。模型边缘相同，两种乘积无需前面的 2。用 Markov 不等式并合并两侧，可丢去的大小与约数数目尾质量分别 $\ll e^{-R/\log w}$ 和 $\ll(\log w)/H$。再加上 $p>w$ 的平方尾部，置
$$
 E_0=w^{-1}+e^{-R/\log w}+(\log w)/H\ll (\log U)/U.               \tag{5}
$$
区间 $I_N$ 的平方尾部同样适用上一段的前缀估计，至多花常数因子。用同一无限模型将有限奇数标记与 (3) 耦合，除这些坏事件外 (4) 与 $bO_1=aO_0$ 完全相同。因此
$$
 \left|\sum_{j\in S}\mu_j-c_{\tau,a/b}\right|\ll E_0,\qquad
 0\le\sum_{j\in S}\mu_j\le1.                                       \tag{6}
$$
这里比较的是同一目标奇数标记的两种质量。

## 3. 精确算术识别与高频

置 $\Delta(n)=\Omega_{p>w}(n+1)-\Omega_{p>w}(n)$，并对 $j\in S$ 置
$$
 s_j=\nu_2\tau(d_0)-\nu_2\tau(d_1),\qquad t_j=m+s_j,\qquad
 |s_j|\le\frac{\log H}{\log2}.                                     \tag{7}
$$
当两端在 $p>w$ 都无平方因子时，$\tau(n+i)=\tau(d_w(n+i))\,2^{\Omega_{p>w}(n+i)}$。所以原比值等于 $2^ma/b$ 恰要求 (4) 的奇数标记并有 $\Delta(n)=t_j$。去除截断例外后，原 dyadic 计数除以 $N$ 等于
$$
 A=\frac1N\sum_{\substack{n\in I_N\\j(n)\in S}}
                 {\bf1}_{\Delta(n)=t_{j(n)}}
 \quad\text{加上 }O(E_0).                                           \tag{8}
$$
此处换回所有 $j(n)\in S$ 的 $n$ 时，含大素数平方的两边指标可不同，但只计入同一平方尾上界。

取偶实函数 $\eta\in C_c^\infty(\mathbb R)$，在 $[-1,1]$ 等于 1，在 $[-2,2]$ 外为零。写 $\widehat\eta(u)=\int\eta(t)e(-ut)\,dt$，定义实变量核 $K_R(y)=R^{-1}\widehat\eta(y/R)$。对 $R>4$ 及整数 $k$，有 $K_R(k)=\int_{-1/2}^{1/2}\eta(R\alpha)e(\alpha k)\,d\alpha$。用傅里叶反演处理 (8)。对于固定 $j=(d_0,d_1)$ 及 $1/R\le|\alpha|\le1/2$，我们证明
$$
 \left|\sum_{n\in I_N:\, j(n)=j}e(\alpha\Delta(n))\right|
        \le H^2BN e^{-c\sqrt U}.                                    \tag{9}
$$
令 $P=\prod_{p\le w,\ p\nmid d_0d_1}p$，乘法函数取
$f(x)={\bf1}_{(x,P)=1}e(-\alpha\Omega_{p>w}(x))$，
$g(x)={\bf1}_{(x,P)=1}e(\alpha\Omega_{p>w}(x))$。
在 $x=0$ 处可延拓取零。对每个 $p>w$ 有 $f(p)=e(-\alpha)$，可在 H 取频率 $-\alpha$。余下条件是 $d_0\mid n,d_1\mid n+1$，且这些因子上的赋值恰好相等。分别对 $r_i\mid \operatorname{rad}(d_i)$ 用 Möbius 排除更高赋值，所得条件为 $d_0r_0\mid n,\ d_1r_1\mid n+1$，系数为 $\mu(r_0)\mu(r_1)$。两个模数互素，每一项为模 $q=d_0r_0d_1r_1\le d_0^2d_1^2\le e^{4R}$ 的一个余类；两端的 $P$ 互素性已包含在 $f,g$ 里。项数至多 $\tau(d_0)\tau(d_1)\le H^2$。应用 H 即得 (9)，对所选奇数比无额外要求。这个展开也可对照原仓库的 tau_smooth_class_from_progressions。[CRT 类估计](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/LowFrequency/TauArithmeticCRT.lean#L82)

原反演积分与用 $\eta(R\alpha)$ 截断的积分之差支撑于上面的高频带。每类的平移只乘 $e(-\alpha t_j)$，绝对值等于 1。结合 $\#S\le T^2$、$\|1-\eta\|_\infty=O(1)$、(9)，得
$$
 A=\frac1N\sum_{n\in I_N:\,j(n)\in S} K_R(\Delta(n)-t_{j(n)})
      +O(T^2H^2e^{-c\sqrt U}).                                      \tag{10}
$$
这里的 $T^2$ 只花在高频；$2U^{1/4}+2\log U-c\sqrt U\to-\infty$ 的速率足以吸收任一固定对数幂。

## 4. 低频在全部平移上一致

令 $W_R(y)=R^{-1}(1+|y|/R)^{-2}$。由 $\widehat\eta,\widehat\eta'$ 的快速衰减、均值定理和整数格的积分比较，当 $R\ge1$ 时
$$
 \sum_{k\in\mathbb Z}W_R(k)\ll1,\quad
 \sum_k |K_R(k)|\ll1,\quad \sum_k |kK_R(k)|\ll R .
$$
例如 $|K_R(k)|\ll R^{-1}(1+|k|/R)^{-4}$ 可同时推出后两式。又 $\sum_k K_R(k)=1$，因为平滑紧支函数的 Poisson 求和给出 $\sum_k K_R(k)=\sum_{\ell\in\mathbb Z}\eta(R\ell)=\eta(0)$ 对 $R>2$ 成立。若 $0\le\epsilon\le1,\ |h|\le\epsilon R$，则
$$
 |K_R(y+h)-K_R(y)|\ll\epsilon W_R(y).                              \tag{11}
$$
证明是用 $R^{-2}|\widehat\eta'((y+th)/R)|\ll R^{-2}(1+|y|/R)^{-2}$ 在 $0\le t\le1$ 上积分。

现在 $|\Delta(n)-\Delta_z(n)|\ll v^2$。实际上每个 $n+i\le2N$ 中 $p>z$ 的总重数不超过 $\log(2N)/\log z$，而 $\log z\ge \log N/(2v^2)$ 对大 $N$ 成立。取 $\epsilon=Cv^2/R\ll U^{-1/8}$，足够大 $N$ 下可用 (11)。为控制**真实的**平移包络，先在 (2) 取 $G(j,k)=W_R(k-t_j)$。L 给出 $\sup_k M\{k\}\ll U^{-1/2}$，整数平移保持格和不变，(6) 遂给出
$$
 \frac1N\sum_{n\in I_N:\,j(n)\in S} W_R(\Delta_z(n)-t_{j(n)})
 \ll U^{-1/2}+e^{-cv}.                                               \tag{12}
$$
再用 (11) 将 (10) 中的 $\Delta$ 换为 $\Delta_z$，代价至多 $\ll\epsilon(U^{-1/2}+e^{-cv})$。这一步允许 $j$、大素数贡献和剩余带彼此相关。最后在 (2) 取 $G(j,k)=K_R(k-t_j)$。两次测试的模都以绝对常数统一控制；(2) 只收一次 $e^{-cv}$，与类型数及 $m$ 无关。因此
$$
 A=\sum_{j\in S}\mu_j\sum_k M\{k\}K_R(k-t_j)
       +O(T^2H^2e^{-c\sqrt U}+e^{-cv}+\epsilon U^{-1/2}).           \tag{13}
$$
两类指数小项中的正数 $c$ 可各自变小。

## 5. 提取高斯并回到普通前缀

由 L、核的格点绝对和、$\sup_t|D'_U(t)|\ll U^{-1}$（对正态密度直接求导），对所有整数 $t$ 同时有
$$
 \sum_k M\{k\}K_R(k-t)
   =\sum_k D_U(k)K_R(k-t)+O(U^{-1})
   =D_U(t)+O(U^{-1}+R/U).                                           \tag{14}
$$
第二个等号逐项使用 $|D_U(k)-D_U(t)|\ll |k-t|/U$，再用核的格点和等于 1 与一阶绝对矩。再次用同一导数界和 (7)，有 $|D_U(m+s_j)-D_U(m)|\ll(\log H)/U$；所以 (6)、(8)、(13)、(14) 给出 dyadic 版 (1)。

各误差按归一后概率计。平方、光滑和约数数目的截断合计 $O((\log U)/U)$，高频为 $O(U^2e^{2U^{1/4}-cU^{1/2}})$，筛误差为 $O(e^{-cU^{1/16}})$，去掉 $z$ 以上素数对平移核的误差为 $O(U^{-1/8}U^{-1/2})=O(U^{-5/8})$，平滑高斯的误差为 $O(U^{-3/4}+U^{-1})$，而各类中心移动只花 $O((\log U)/U)$。将截断模型质量换成 (3) 另花 $O(E_0 U^{-1/2})$。这些界全部对 $m$ 一致。

最后把 $U$ 写回 $\log\log X$。令 $M_0=\lfloor X\rfloor+1,\ M_{j+1}=\lfloor M_j/2\rfloor$，取首个 $M_J\le\sqrt{M_0}$。各 $[M_{j+1},M_j)$ 与 $I_{M_{j+1}}$ 最多相差一个整数，底部遗漏的区间长度 $O(\sqrt X)$，各区间首端都 $\ge(\sqrt{M_0}-1)/2$。故各自的 $\log\log M_{j+1}$ 与 $U$ 相差 $O(1)$。对任意 $u\asymp U$ 有
$\sup_t|\partial_u D_u(t)|\ll U^{-3/2}$，这是因为 $(1+y)e^{-y}$ 在 $y=t^2/(4u)\ge0$ 有界。各个 dyadic 公式乘回对应长度加总，长度和与 $X$ 至多相差 $O(\sqrt X+\log X)$。除以 $X$，另付 $O(U^{-3/2}+(\sqrt X+\log X)/X)$，即得 (1)。在所述中心窗口有 $D_U(m)\gg U^{-5/8+\delta}$，利用已证 $c_{\tau,a/b}>0$ 即得相对式。证毕。

## 与已有结果的关系

Tao–Teräväinen 在 arXiv:2512.01739v2 的备注 4.2 给出固定奇数比、对全部整数 $m$ 一致的同形高斯主项，并沿用正文的例外尺度集合。其归一化计数误差为 $O(U^{-1/2-c})$，其中 $c>0$。本文在上述四项已证明输入下估计每个充分大的实数截点，绝对误差为 $O_{a,b}(U^{-5/8})$。 [Tao–Teräväinen，备注 4.2](https://arxiv.org/html/2512.01739v2#S4.SS5)

Ringer 的预印本推论 4.7 给出每个固定正有理比值在所有充分大截点上的主项，除数比情形的误差写作乘在主项尺度上的 $o(1)$。附录 C.2 也在固定 $m$ 下推导该主项。Eberhard 的期刊论文证明每个正有理数都是相邻约数个数之比，且出现无穷多次。 [Ringer，推论 4.7](https://hexagonmath.org/pdf/2612.01141v1#page=27) · [Ringer，附录 C.2](https://hexagonmath.org/pdf/2612.01141v1#page=76) · [Eberhard，JNT 281，426–428 页](https://doi.org/10.1016/j.jnt.2025.10.002)

固定上游版本的 EPS 约数定理处理 $\tau(n)=\tau(n+1)$，对应本文的 $a=b=1$、$m=0$。本文使用该版本的高频估计、联合筛法与独立素数模型，对固定奇数比的各个奇部类型保留它们各自的整数平移。 [上游 EPS 约数定理](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Assembly/AllScalesEPSMain.lean#L41-L51)
