# 有界复制的良基性与 n-FSS

**每个固定正整数阶的 n-FSS 都良基。** 这包括 1-FSS（PrSS）、2-FSS（DFSS）和任意更高的有限阶。允许所有有限自然数词作为输入，包括含 0 的主显示及不满足规范条件的词。外部 `Limit` 也良基。

[一般定理的完整证明](Proof.md) · [n-FSS 的定义、应用与反例](n-FSS.md) · [Lean 入口](BoundedCopying.lean) · [返回目录](../README.md)

## 核心结论

对一个有限自然数词，可以截成真前缀，也可以降低末字母。还允许把 $p b x$ 变为 $p b r$，其中 $x$ 是末字母，而 $b$ 是以 $z\lt x$ 开头的非空块。接上的 $r$ 可以是无限周期词 $bbb\cdots$ 的任意有限前缀。

给每对字母 $(z,x)$ 预先指定一个自然数 $D(z,x)$。只要每次 $b$ 中 $z$ 的出现次数不超过 $D(z,x)$，**上述操作就不可能无限进行**。复制的长度可以任意大，整个函数也可以无界。证明的关键是从假想的反例中消去至少一种可用的复制起点，按可用起点的种数归纳。

| 允许的变化 | 结论 | Lean 定理（省略 `OrdinalAnalysis.`） |
| --- | --- | --- |
| 允许的起点字母集合有限，出现次数有统一上界 | 良基 | [`Bounded.wellFounded`](BoundedCopying/BoundedWellFounded.lean) |
| 起点任意，按字母对预先设界 | 良基 | [`Bounded.local_wellFounded`](BoundedCopying/BoundedScope.lean) |
| 只允许起点 0，每一步都能重新选界 | 有无限路径 | [`Bounded.free_not_wellFounded`](BoundedCopying/BoundedScope.lean) |
| n-FSS 固定正整数阶，包含 `Limit` | 良基 | [`Father.MainDisplay.total` 与 `Father.all_top`](BoundedCopying/FatherWellFounded.lean) |
| 每步从 $1$ 到 $D$ 任意选阶 | 良基 | [`Father.MainDisplay.mixed_total` 与 `Father.mixed_wellFounded`](BoundedCopying/FatherVarying.lean) |
| 每步用当前词长加一作为阶数 | 有无限路径 | [`Father.MainDisplay.varying_raw_not_wellFounded` 与 `Father.varying_not_wellFounded`](BoundedCopying/FatherVarying.lean) |

这里的良基性只针对**展开关系**。它保证展开秩存在，未计算具体的 BM4 秩，也未断言 `compare` 的字典序是良序。Lean 形式化的是[明确写出的数学规则](n-FSS.md)，没有验证 JavaScript 运行时或输入解析器。

## 复现

需要 Git 和 [elan](https://github.com/leanprover/elan)。在终端中依次运行以下命令。

```sh
git clone https://github.com/Hydrogenated233/googology.git
cd googology/bounded-copying
lake build
lake env lean -DwarningAsError=true Audit.lean
```

[lean-toolchain](lean-toolchain) 固定使用 [Lean 4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1)。首次使用时 elan 可能需要下载该工具链。[依赖清单](lake-manifest.json) 的外部包列表为空。所有证明、[边界示例](BoundedCopying/Examples.lean)和审计仅使用这套工具链，构建时把警告视为错误。

[Audit.lean](Audit.lean) 逐项打印 13 个入口定理的公理依赖，并扫描本项目导入的所有声明。允许的公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。如果发现其他公理，包含 `sorryAx`，命令将以错误退出。复核时可直接阅读每个入口的 `#print axioms` 输出。

## 阅读代码

Lean 的关系参数按「子式、原式」排列。数学上写 $s\to t$，Lean 中写 `Move d A t s` 或 `Edge d t s`。在有外部顶点的定义中，`none` 表示 `Limit`，`some []` 表示空词。

- 从 [BoundedMove](BoundedCopying/BoundedMove.lean) 看三种操作，从 [BoundedWellFounded](BoundedCopying/BoundedWellFounded.lean) 看归纳如何闭合。[证明正文](Proof.md) 按论证顺序链接到各个中间引理。
- [Father](BoundedCopying/Father.lean) 定义非负 `value-1` 显示下的规则。[FatherWellFounded](BoundedCopying/FatherWellFounded.lean) 给出向一般定理的嵌入及主显示的定义。[FatherDisplays](BoundedCopying/FatherDisplays.lean) 证明选根算法和逐项平移的一致性。
