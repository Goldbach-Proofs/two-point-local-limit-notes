# 移动位移、固定等差数列上的二维局部极限定理

2026 年 12 月 12 日无条件整合稿。数学推导沿用 12 月 11 日公开的中文稿。正文中的上游源码链接已更新至本次无条件验证采用的版本。

**证明状态**　[无条件 Lean 定理](../lean/TwoPointUnconditional.lean)涵盖主项、绝对误差和中心区间相对误差。四项解析输入均已有证明。本地验证包括独立导入、公理检查与内核重放。稿件未经人工同行评审。

**四项解析输入**　[完整声明](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/LiteratureInputs.lean)保留原稿的参数范围和量词。[上游汇总文件](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/AllDischargedInputs.lean)给出前两项的最终声明，并导入后两项。下列证明均在同一固定版本上使用。

1. **ModFiveThetaInput。** [无条件模 $5$ 桥接](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/AntBridge/ModFiveThetaBridge.lean) 给出 `modFiveThetaInput_proved`，汇总为 `proved_mod_five_theta_input`。经典纸面来源为 [Koukoulopoulos，定理 12.1](https://doi.org/10.1090/gsm/203)。
2. **ColemanVKPrimeSumInput。** [无条件 Coleman–VK 桥接](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/AntBridge/ColemanVKBridge.lean) 给出 `colemanVKPrimeSumInput_proved`，汇总为 `proved_coleman_vk_input`。解析来源为 [Coleman 定理 2](https://doi.org/10.1112/S0025579300013000) 和 [Tao–Teräväinen §4.1](https://arxiv.org/pdf/2512.01739v2#page=36)。
3. **MRTShortExponentialInput。** [MRT 完整桥接](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/MrtFullBridge.lean) 以社区证明构造 `proved_mrt_short_exp_input`。原始解析来源是含勘误的 [Matomäki–Radziwiłł–Tao 定理 1.7，v3](https://arxiv.org/pdf/1503.05121v3#page=6)。
4. **OpenAI007WordwiseTraceAndCutInput。** [完整桥接](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Community/Oai007FullBridge.lean) 将逐词迹、删点包络、截断权重 G1–G3 构造为 `proved_oai007_input`。 [OpenAI 007 预印本](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf) 是纸面起点。此处移动参数的完整接口以固定上游 Lean 版本为准。

**历史引文与署名**　原稿由 **lXiaoSel1** 发布。2026 年 12 月 11 日原稿所用 [旧版接口](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/54ddb4109cf324e2c24b20917504e958e889082c/lean/AllScalesEPSElliott/LiteratureInputs.lean#L23-L135)、[模 $5$ 旧条目](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/20ca97e586ad2d25691281efa4ad866297136f83/lean/Conjectures/Erdos/EpsModFiveTheta.lean#L260)及[合并记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9764)、[Coleman–VK 旧条目](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/20ca97e586ad2d25691281efa4ad866297136f83/lean/Conjectures/Erdos/EpsColemanVkPrimeSum.lean#L1255)及[合并记录](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9767)、[旧版 GRH 依赖](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/20ca97e586ad2d25691281efa4ad866297136f83/lean/Migrated/lsernau/grh-lean/grh_show_term/src/Main.lean#L17)、[三项组合](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/54ddb4109cf324e2c24b20917504e958e889082c/lean/AllScalesEPSElliott/Community/HarvestGlue.lean#L206-L224)及[逐词迹](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9815)、[删点包络](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9799)、[截断权重](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/9761)合并记录均作为历史来源保留。旧版 GRH 依赖不属于本版四项构造的证明链。上游 Visio-Vanitas、社区证明作者及 AI 写作和复核分工见 [贡献与 AI 使用说明](../CREDITS.md)。

## 定理

写 $\omega(t)=\sum_{p\mid t}1$、$\Omega(t)=\sum_p\nu_p(t)$，两者在 $1$ 处均为零，$\log$ 表示自然对数。存在绝对常数 $c>0$，对每个固定整数 $\ell\ge1$，存在 $X_0(\ell)$、$C_\ell>0$，使得对每个实数 $X\ge X_0(\ell)$，令 $U=\log\log X$，均有
$$
 \left|\frac{\ell}{X}\#\{1\le n\le X:\ n\equiv b\pmod\ell,\
   F_1(n)=k_1,\ F_2(n+h)=k_2\}-G_U(k_1,k_2)\right|
 \le C_\ell U^{-9/8},                                             \tag{1}
$$
其中
$$
  G_t(x_1,x_2)=\frac{1}{2\pi t}
    \exp\!\left(-\frac{(x_1-t)^2+(x_2-t)^2}{2t}\right).
$$
同一个不等式覆盖所有整数 $1\le h\le\exp(c\sqrt U)$、所有剩余类 $b\bmod\ell$、两端分别选择的 $F_1,F_2\in\{\omega,\Omega\}$ 和所有 $(k_1,k_2)\in\mathbb Z^2$。特别地，对固定 $0<\delta<1/8$，在 $((k_1-U)^2+(k_2-U)^2)/(2U)\le(1/8-\delta)\log U$ 内，(1) 给出相对误差 $O_\ell(U^{-\delta})$。这是由该区域内 $G_U(k)\ge U^{-9/8+\delta}/(2\pi)$ 直接相除得到的。区域以外 (1) 仍是统一绝对误差。

## 一、保留素数上的算术转移和模型点质量

取整数区间 $[N,2N)$，本节至第四节暂记 $U=\log\log N$。设
$$
 v=U^{1/16},\qquad z=\lfloor N^{1/v^2}\rfloor,\qquad R=U^{1/4},
 \qquad q=h\ell,\qquad P=\{p\ \text{素数}:p\le z,\ p\nmid q\}.
$$
将 $n\equiv b\bmod\ell$ 的原始求和记成有限正测度积分
$$
 \mathcal A(H)=\frac{\ell}{N}
   \sum_{\substack{N\le n<2N\\n\equiv b\bmod\ell}}H(n).
$$
高频定理给出绝对常数 $c_h>0$（见第三节）。以下只要求 $1\le h\le\exp(c_h\sqrt U)$。对每个固定 $\ell$，从充分大 $N$ 开始，同时有 $1\le h\le N$、$1\le\ell\le N^{1/8}$、$16\le v\le(\log N)/8$ 及 $2\le z\le N^{1/v^2}$。这些正好是移位筛转移的全部尺度条件；$b$ 可任取，且 $N\le n+h<3N$。[移位筛定理第 210 行](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Applications/ShiftedSmoothPairTransfer.lean#L210-L222) · [本版本的筛法、光滑尾及 Mertens 输入来源](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Applications/ShiftedOmegaDyadic.lean#L33-L42)

令 $t_1=n,t_2=n+h$。对 $\omega$ 置 $g_F(a)=\mathbf1_{a>0}$，对 $\Omega$ 置 $g_F(a)=a$。定义整向量
$$
 Z=(F_1(t_1),F_2(t_2)),\qquad A_i=\sum_{p\in P}g_{F_i}(\nu_p(t_i)).
$$
**引理 1。** 存在概率分布 $M$ 在 $\mathbb Z^2$ 上，使每个有界测试 $L$ 都满足
$$
 |\mathcal A(L(A))-\mathbb E_M L|
 \le C\ell\|L\|_\infty e^{-c_0v}.                                  \tag{2}
$$
且对所有格点 $j$，有
$$
 |M\{j\}-G_U(j)|\ll_\ell\frac{\log(2+U)}{U^{3/2}},
 \qquad \sup_j M\{j\}\ll U^{-1}.                                    \tag{3}
$$

**证明。** 对 $p\in P$，$p\nmid h$ 保证 $p$ 不同时整除 $t_1,t_2$。从有符号估值 $J_p=\nu_p(t_2)-\nu_p(t_1)$ 取 $(-J_p)_+,(J_p)_+$ 即还原两个原估值。因此 $L(A)$ 是有符号全向量的单个有界测试，范数至多 $\|L\|_\infty$。在独立素数模型中，各 $J_p$ 独立，零的质量 $1-2/p$，每个 $+a,-a$ 的质量都是 $(1-1/p)p^{-a}$（$a=1,2,\ldots$）。定义 $M$ 为相同二维映射的像分布。对上述单个测试用移位筛，其原始误差为 $CN\|L\|_\infty e^{-c_0v}$、主项为 $N\mathbb E_ML/\ell$，乘 $\ell/N$ 正得 (2)。这也解释了两个坐标在单个素数处的依赖和 $p=2$ 被保留时的零质量。[有符号状态定义第 22–27 行](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Applications/ShiftedSmoothPairTransfer.lean#L22-L27) · [二维坐标的推前映射第 58–107 行](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Applications/Joint2DDyadicHelpers.lean#L58-L107)

令 $V=\sum_{p\in P,\ p\ge5}p^{-1}$。对 $q\ge2$，其不同素因子按递增排列，第 $j$ 个至少 $j+1$，个数至多 $\log q/\log2$。故
$$
 \sum_{p\mid q}p^{-1}\ll 1+\log(1+\log(2q))=O_\ell(\log(2+U)).
$$
$q=1$ 时该和为零。Mertens 公式与 $\log\log z=U-2\log v+o(1)$ 给 $V=U+O_\ell(\log(2+U))$，特别 $V\ge U/2\ge1$。仓库模型局部极限定理适用于**任意有限素集**及上述四种坐标组合，已处理集合可能含 $2,3$ 的卷积，给 $\sup_j|M\{j\}-G_V(j)|\ll V^{-3/2}$。直接微分得
$$
 \sup_x |\partial_tG_t(x)|+\max_{i=1,2}\sup_x|\partial_{x_i}G_t(x)|
   \ll t^{-3/2}\qquad(t\ge1).                                      \tag{4}
$$
事实上，对 $s_i=x_i-t$，对数时间导数为 $-1/t+(s_1+s_2)/t+(s_1^2+s_2^2)/(2t^2)$，空间导数为 $-s_iG_t/t$；将 $s_i/\sqrt t$ 的固定次幂与高斯相乘取上确界即得。介于 $U,V$ 的参数均至少 $U/2$，因此 (4) 给 (3)；点质量上界也直接由模型估计和 $G_V\le(2\pi V)^{-1}$ 得到。□ [任意有限素集上的模型局部极限定理第 218–225 行](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Applications/Joint2DSmoothing.lean#L218-L225)

## 二、两个坐标中被略去的估值

**引理 2。** 写 $E=Z-A$。有绝对 $C>0$ 使 $d=CU^{1/8}$ 满足，对每个固定 $D>0$，
$$
  \mathcal A\{\|E\|_\infty>d\}\ll_{\ell,D} U^{-D}.                 \tag{5}
$$

**证明。** 取 $s=3/2$，记 $Y_q(t)=\sum_{p\mid q}\nu_p(t)$。非负除数展开
$$
 s^{Y_q(t)}=\sum_{e\mid t}c_q(e)
$$
的系数乘性，$c_q(1)=1$；当 $p\mid q$ 时 $c_q(p^a)=(s-1)s^{a-1}$，其余素数的正次幂系数为零。在每个素数幂上作望远镜求和即可验证恒等式。因 $\lfloor3N/e\rfloor\le3N/e$，且 $s<2$，有
$$
 \sum_{t\le3N,\ t\ge1}s^{Y_q(t)}
 \le 3N\prod_{p\mid q}\!\left(1+\sum_{a\ge1}\frac{(s-1)s^{a-1}}{p^a}\right)
 =3N\prod_{p\mid q}\frac{1-1/p}{1-s/p}
 \le 3N\exp\!\left(C_s\sum_{p\mid q}\frac1p\right).
$$
最后一步来自 $\log(1+(s-1)/(p-s))\le(s-1)/(p-s)\ll_s1/p$，也涵盖 $p=2$。分别让 $t=n,n+h$，逐端放大到完整区间后用 Markov 不等式。两端中至少一个 $Y_q(t)>U^{1/8}$ 的归一质量至多
$$
 6\ell\,s^{-U^{1/8}}\exp(C_s\sum_{p\mid q}1/p)
 \ll_{\ell,D} U^{-D}.
$$
此外，每个 $t_i\le3N$ 从 $p>z$ 得到的总估值至多 $\log(3N)/\log z\ll v^2=U^{1/8}$。这些上界也控制不同素因子的个数。于是每端遗漏量至多 $Y_q(t_i)+O(U^{1/8})$，取足够大的绝对 $C$ 即得 (5)。当 $2^a\mid h$ 且 $a$ 很大时，$q$ 的乘积里仍只出现一个 $p=2$ 因子，它对**整份估值**计价；因此两端同选 $\Omega$ 及 $b$ 或 $b+h$ 与 $\ell$ 不互素时也适用。□

## 三、高频反演和依赖于样本的二维核扰动

取固定偶实函数 $\eta\in C_c^\infty(\mathbb R)$，$0\le\eta\le1$，在 $[-1,1]$ 上为 $1$，在 $[-2,2]$ 外为零。以 $e(t)=\exp(2\pi it)$ 定义傅里叶变换 $\widehat\eta(y)=\int\eta(t)e(-ty)\,dt$，令
$$
 K_R(y)=R^{-1}\widehat\eta(y/R),\quad
 W_R(y)=R^{-1}(1+|y|/R)^{-2},\quad
 K_R^{(2)}(y)=K_R(y_1)K_R(y_2).
$$
**引理 3。** 若 $R\ge4$，则对每个 $k\in\mathbb Z^2$，
$$
 |\mathcal A\{Z=k\}-\mathcal A(K_R^{(2)}(Z-k))|
     \ll \ell e^{-c_1\sqrt U}.                                      \tag{6}
$$
且对充分大的 $N$，
$$
 |\mathcal A(K_R^{(2)}(Z-k))-\mathcal A(K_R^{(2)}(A-k))|
     \ll_\ell U^{-9/8}.                                               \tag{7}
$$

**证明。** 整点指示的傅里叶反演在 $[-1/2,1/2]^2$ 上积分。插入乘子 $\eta(R\alpha_1)\eta(R\alpha_2)$ 即得 $K_R^{(2)}(Z-k)$，因为支集在该方形内且核是偶函数。两积分之差的非零区域至少有一坐标 $U^{-1/4}\le|\alpha_i|\le1/2$。函数 $e(\alpha_iF_i(t))$ 在互素乘法下乘性，对每个素数 $p$ 值恒为 $e(\alpha_i)$，且绝对值为 $1$。若只有 $\alpha_2$ 为高频，就应用对称高频定理的**右因子**结论；若 $\alpha_1$ 为高频，用左因子结论。定理在上述 $h$ 范围和所有 $\ell,b$ 对原始算术和给 $BN e^{-c_1\sqrt U}$。积分区域面积为 $1$，目标格点相位绝对值恒为 $1$。乘 $\ell/N$ 即得 (6)。[对称高频定理两侧结论第 238–253 行](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Stage2Elliott/IntervalPhaseDecay.lean#L238-L253)

由 Schwartz 衰减，$|e'|\le R$ 时有
$$
 |K_R(y+e')|\ll W_R(y),\qquad
 |K_R(y+e')-K_R(y)|\ll (|e'|/R)W_R(y).
$$
第二式是在两端之间积分 $K_R'$；距离至多 $R$ 时两处的 $1+|y|/R$ 至多相差因子二。由乘积差的两项展开，当 $\|E\|_\infty\le d\le R$ 时，核差绝对值至多
$$
 C(d/R)\,W_R(A_1-k_1)W_R(A_2-k_2).
$$
对例外集直接用两核乘积的一致界 $O(R^{-2})$。对包络则用 (2) 的**一次**测试和 (3) 的原子上界。由于 $\sum_{j\in\mathbb Z}W_R(j)\ll1$，得到
$$
 \mathcal A\!\left(W_R(A_1-k_1)W_R(A_2-k_2)\right)
 \ll U^{-1}+\ell R^{-2}e^{-c_0v}.
$$
两坐标同处一个算术样本，该计算允许 $E$ 任意依赖于 $A$。由 (5)、$d/R\ll U^{-1/8}$ 得 (7)。□

## 四、恢复高斯与实数截点

**引理 4。** 对每个允许的 $h,b,k,F_1,F_2$，
$$
 |\mathcal A\{Z=k\}-G_U(k)|\ll_\ell U^{-9/8}.                     \tag{8}
$$

**证明。** 由 (2)，$\mathcal A(K_R^{(2)}(A-k))$ 与 $\sum_j M\{j\}K_R^{(2)}(j-k)$ 相差 $O(\ell R^{-2}e^{-c_0v})$。一维核满足
$$
 \sum_{j\in\mathbb Z}K_R(j)=1,\qquad
 \sum_j|K_R(j)|\ll1,\qquad\sum_j|jK_R(j)|\ll R.
$$
第一式是 Poisson 求和 $\sum_{a\in\mathbb Z}\eta(Ra)=\eta(0)=1$，其余两式由 Schwartz 衰减与积分比较得到。先以 (3) 逐原子替换 $M\{j\}$，损失 $O_\ell(\log(2+U)U^{-3/2})$ 乘以有界的核绝对值总和。再以 (4) 的空间导数分别沿两个坐标平移，高斯卷积与 $G_U(k)$ 相差至多
$$
 O(U^{-3/2})\sum_{a_1,a_2}(|a_1|+|a_2|)
                  |K_R(a_1)K_R(a_2)|=O(U^{-5/4}).
$$
各个指数衰减误差对充分大 $U$ 均小于 $U^{-9/8}$。合并 (6)、(7) 即得 (8)。□

最后恢复 $U_X=\log\log X$。从 $M_0=\lfloor X\rfloor+1$ 开始，每当 $M_j\ge2\sqrt X+2$ 时，取 $N_j=\lfloor M_j/2\rfloor$、$M_{j+1}=N_j$。剥下 $[N_j,2N_j)$，另外的区间 $[2N_j,M_j)$ 至多一个整数。全部余段和余点合计 $O(\sqrt X+\log X)$，所有保留区间的左端均有 $\sqrt X\le N_j\le X$。因此 $U_X-\log2\le U_j=\log\log N_j\le U_X$。取 $c=c_h/2$，充分大时 $c\sqrt{U_X}\le c_h\sqrt{U_j}$，同一个 $h$ 在每一段都合格。

将 (8) 各自乘 $N_j/X$，再相加。由 (4) 的时间导数，所有 $G_{U_j}(k)$ 可换成 $G_{U_X}(k)$，总代价 $O(U_X^{-3/2})$。权重和 $\sum_j N_j/X=1+O((\sqrt X+\log X)/X)$；余段原始计数乘 $\ell/X$ 后也至多 $O(\ell(\sqrt X+\log X)/X)$。于是得到 (1)。□

## 与已有结果的关系

Andreevski 在 arXiv:2610.28328v1 的定理 1.1 给出位移 $1$ 时四种 $\omega,\Omega$ 组合的二维局部律，对所有整数格点一致，绝对误差可取 $O(U^{-1-1/16})$，截点取自一个对数密度为 $1$ 的集合。文中也指出其方法可用于固定平移。本文的无条件结论覆盖每个充分大的实数截点，在固定等差数列上允许 $h$ 在所述区间内随 $X$ 变动。 [Andreevski，定理 1.1 及其后的说明](https://arxiv.org/html/2610.28328v1#S1)

Wang–Yi 在 arXiv:2610.16394v1 的定理 1.2 处理两个固定、非比例的正仿射形式上的 $\Omega$，给出任意有界测试函数相对于单点经验边缘乘积的全截点估计。其误差为 $O((\log U)^{5/2}/\sqrt U)$ 乘测试函数的一致范数，隐含常数依赖仿射形式的系数。本文估计两种计数函数的各个联合格点，误差为 $O_\ell(U^{-9/8})$。 [Wang–Yi，定理 1.2](https://arxiv.org/html/2610.16394v1#S1)

固定上游版本已有位移 $1$、无等差数列限制的二维点质量定理，以及移动位移下一维不同素因子计数之差的定理。本文使用该版本的任意有界测试转移、任意保留素集的二维模型和双侧高频估计，再控制两个坐标各自遗漏的素因子估值。 [上游相邻二维定理](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Applications/Joint2DPrefixLLT.lean#L325-L342) · [上游移动位移一维定理](https://github.com/Visio-Vanitas/all-scales-eps-elliott/blob/c0eb4c84dda75f7c2baaa7927cfa5b72f695a960/lean/AllScalesEPSElliott/Applications/ShiftedOmegaLLT.lean#L19-L29)
