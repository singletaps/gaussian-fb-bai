# 固定预算高斯最优臂识别

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25286116.svg)](https://doi.org/10.5281/zenodo.25286116)

**研究稿 · 部分 Lean 4 形式化 · 有理证书复核**

给定 $K$ 条高斯臂、已知共同方差 $\sigma^2$ 和最佳臂的最小间隔 $\Delta>0$，策略自适应地抽样恰好 $n$ 次，再推荐一条臂。我们关心整个间隔类上最坏错误概率的极小极大指数。若再给策略一个满足 $\bar\mu\le m\le\mu_*-(K-1)\Delta/K$ 的位置参考值，指数会提高多少？

研究稿给出的结论是，只有三臂情形出现严格差距。下表取 $\Delta=\sigma=1$，一般情形乘以 $\Delta^2/\sigma^2$。各行都是**纸稿主张**。

| 臂数 | 无参考值 | 有参考值 | 建议阅读 |
|---|---|---|---|
| $K=2$ | $1/8$ | $1/8$ | [模型与换测度](docs/高斯最优臂识别.md) |
| $K=3$ | $125/1152<E^*(3)\le543/5000$ | $1/9$ | [小臂数稿](docs/三四臂无参考值.md) §4–6 |
| $K=4$ | $3/32$ | $3/32$ | [小臂数稿](docs/三四臂无参考值.md) §3 |
| $K\ge5$ | $(K-1)/(2K^2)$ | $(K-1)/(2K^2)$ | [方差引理](docs/方差引理.md) |

三臂精确值仍未确定。区间的绝对宽度为 $67/720000$，相对下端点的宽度为 $0.08576\%$。另见[有参考值模型](docs/小臂数与参考值.md)及[有限维递推与极限存在性](docs/复合模型的指数.md)。

## 核验范围

- **定理 7** 的有序出界结论先固定参考均值和三条候选实例，再允许任意后续分配。换测度和停时的概率论证见研究稿。
- **定理 8** 的确定性 Bellman 算子在单位间隔矩阵域上定义。对每个固定的 $R\ge1$，[Lean 已证明](lean/GaussianBAI/Theorem8_K3HjiCeiling.lean#L1741)有限步上下界和极限 $125/1152$。完整三臂实验的最优指数 $E^*(3)$ 是另一个量。
- **定理 5** 的实数对偶、整数求值、树和剪枝正确性已有内核证明。[补充定理](lean/ReviewAssembly.lean#L167)将各区域合并为一个条件结论。给定检查通过的整份证书，即得全域确定性下界。该份证书的通过结果来自原生计算。流式复核与还原完整树的复核分别运行。
- **纸面证明**仍承担自适应策略、鞅集中、有限网、去盒化与渐近极限等步骤。当前版本没有从高斯实验直接推出极小极大错误指数的端到端 Lean 定理。

## 本地复核

在装有 Bash、Git、gzip、elan 和 Python 3.10 的 Linux 或 WSL 环境中，从仓库根目录运行。首次构建较慢，已有缓存时的复核时间不能用来估计首次构建。

```bash
(cd lean && lake exe cache get)
bash lean/verify_lean.sh

python3.10 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python verification/verify_python.py
```

`--fast` 跳过定理 5，`--stress` 额外运行使用浮点数的随机测试。生成器用于搜索证书，复核时不必运行。详见[逐项对应](FORMALIZATION.md)、[核验记录](audit/VERIFICATION.md)和[相关工作](RELATED_WORK.md)。

Gemini 参与主要 Lean 形式化、Bellman 递推和四臂证书检查器正确性证明。Codex 参与三臂量词修订、四臂全域拼接、第二套读取程序、纸稿校订与复核。当前版本尚待人工审阅。引用信息见 [CITATION.cff](CITATION.cff)，代码按 [MIT License](LICENSE) 开源。
