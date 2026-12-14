# Lean proofs for *Constructive examples of superadditivity of classical communication via quantum error correcting codes*

Peixue Wu  |  [arXiv:2612.06131](https://arxiv.org/abs/2612.06131) [quant-ph]  |  [PDF](https://arxiv.org/pdf/2612.06131)

This directory contains the Lean 4 formalization of the paper "Constructive examples of superadditivity of classical communication via quantum error correcting codes". It covers the two theorems, the five lemmas, the proposition and the corollary of the manuscript.

## Nonadditivity from quantum error correction

The manuscript relates the additivity problem for classical communication to **quantum error correction**. A code and a family of $k$ unitary errors define a quantum channel $\Phi_P$. The channel tests whether its input lies in the code. An accepted input undergoes one of the errors, each with probability $1/k$. A rejected input is replaced by the maximally mixed state.

The minimum output entropy $S_{\min}$ of this channel is not additive when two parameters of the code are **in balance**:

- the **rate** $r$, the fraction of the physical dimension occupied by the code, which should be large;
- the **Knill–Laflamme defect** $C_U(P)$, which measures how far the code is from satisfying the Knill–Laflamme condition for these errors, and which should be small.

Precisely, let the code have rate $r\ge 1/k$, and let $c\le 1$ be an upper bound for its defect. Then

```math
D_{\mathrm b}\bigl(r\,\Vert\,1/k\bigr)\;>\;2\,L(c)
\quad\Longrightarrow\quad
S_{\min}\bigl(\Phi_P\otimes\overline{\Phi_P}\bigr)\;<\;2\,S_{\min}(\Phi_P).
```

Here $D_{\mathrm b}$ is the binary relative entropy, $L(c)=c+(1-c)\log(1-c)$, all logarithms are natural, and $\overline{\Phi_P}$ is the complex conjugate channel. The left-hand side of the condition increases with the rate $r$, and the right-hand side increases with $c$.

The two requirements compete. A code with zero defect satisfies the Knill–Laflamme condition, so its rate cannot exceed the quantum Hamming bound $1/k$. At the rate $r=1/k$ the left-hand side vanishes. The criterion therefore applies to codes beyond the Hamming bound whose errors are still nearly distinguishable on every codeword.

A stabilizer code on **50 qubits** with five checks and $2^{17}$ errors achieves this balance. Through Shor’s extension, its entropy gap becomes a gain in the rate of classical communication with entangled inputs. Lean verifies the complete argument.

| Result | Statement | Lean declaration |
| --- | --- | --- |
| Theorem 1: the criterion | The implication displayed above, for every code of rate $r\ge 1/k$ and every family of $k\ge 2$ unitary errors, together with the entropy bounds behind it. | [`QECPaper.theorem_one`](lean/Letter.lean#L48) |
| Theorem 2: the example | The selected 50-qubit channel has defect at most $0.433$, and its entropy gap is larger than $4\times10^{-8}$ nats. | [`QECPaper.december3_deterministic_channel`](lean/DecemberThree.lean#L24) |
| Corollary 1: communication | For both Pauli-extended versions of this channel, the classical capacity exceeds the one-use Holevo information by more than $2\times10^{-8}$ nats per use. | [`QECPaper.december3_operational_coding`](lean/OperationalPhysical.lean#L70) |

The Lean statements of Theorem 2 and Corollary 1 have no hypotheses.

## The general criterion (Theorem 1)

### A channel built from a code

A code is a subspace of $\mathbb C^n$, given by the orthogonal projection $P$ onto it. Its unit vectors are the codewords. The errors are unitaries $U_1,\dots,U_k$ on $\mathbb C^n$. The channel $\Phi_P$ consists of the code test and two branches.

```mermaid
flowchart LR
    A(["input state"]) --> B{"code test:<br/>is the state in the code?"}
    B -- "accept" --> C["one of the k errors acts,<br/>each with probability 1/k"]
    B -- "reject" --> D["the state is replaced by the<br/>maximally mixed state"]
    C --> E(["output"])
    D --> E
```

In formulas,

```math
\Phi_P(X)=\frac1k\sum_{i=1}^{k}U_i\,PXP\,U_i^{\dagger}+\mathrm{Tr}\bigl[(I-P)X\bigr]\,\frac{I_n}{n}.
```

The first term is the accepted branch, and the second term is the rejected branch. For a stabilizer code, the code test is the syndrome measurement: the input is accepted if all checks have the trivial outcome. [Channel](lean/SingleProjected.lean#L13) · [Minimum output entropy](lean/SingleProjected.lean#L85)

### Rate and Knill–Laflamme defect

The **rate** of the code is the fraction of the physical dimension that it occupies:

```math
r=\frac{\mathrm{rank}\,P}{n}.
```

It is a ratio of dimensions, not of numbers of qubits. The **Knill–Laflamme defect** of the code with respect to the errors is

```math
C_U(P)=\Bigl(\,\sup_{\psi}\,\sum_{i\ne j}\bigl|\langle U_i\psi,U_j\psi\rangle\bigr|^2\Bigr)^{1/2},
```

where the supremum is over all codewords $\psi$. For a fixed codeword, the sum is the squared Hilbert–Schmidt distance between the identity and the Gram matrix of the error states $U_1\psi,\dots,U_k\psi$. The defect is the largest such distance over the code. [Definition](lean/SingleDefect.lean#L16)

Proposition 1 relates the defect to error correction.

- **The defect depends only on the operators of the Knill–Laflamme condition.** It is the supremum of the operator norms of $P(\sum_{i\ne j}W_{ij}U_i^{\dagger}U_j)P$ over all Hermitian weights $W$ with zero diagonal and unit Hilbert–Schmidt norm. [`defect_eq_physical_sup`](lean/SingleDual.lean#L232)
- **Zero defect is the Knill–Laflamme condition.** $C_U(P)=0$ holds if and only if $PU_i^{\dagger}U_jP=\delta_{ij}P$ for all $i,j$. This is the Knill–Laflamme condition of a nondegenerate code: the errors map the code to mutually orthogonal subspaces, so the error can be identified and undone. Such a code satisfies the quantum Hamming bound $r\le 1/k$. [`defect_zero_iff`](lean/SingleOrthogonal.lean#L44) · [`hamming_bound_of_defect_zero`](lean/SingleOrthogonal.lean#L84)
- **Beyond the Hamming bound the defect cannot vanish.** Every code satisfies $C_U(P)^2\ge (kr-1)/(k-1)$. [`quantitative_hamming_bound`](lean/SingleHamming.lean#L96)
- **A small defect identifies the error on each codeword.** For every codeword, the square-root measurement of its error states finds the error with probability at least $1-C_U(P)^2/k$. [`square_root_measurement_success`](lean/Single.lean#L99)

The measurement in the last item depends on the codeword. No fixed measurement does this for the whole code: for every measurement and every orthonormal basis of the code, there is a basis codeword on which the error is found with probability at most $1/(kr)$. [`fixed_measurement_success`](lean/SyndromeBound.lean#L16)

### The balance between rate and defect

Suppose $r\ge 1/k$ and $C_U(P)\le c\le 1$. Theorem 1 gives the two bounds

```math
S_{\min}(\Phi_P)\;\ge\;\log k-\frac{L(c)}{k},
\qquad
S_{\min}\bigl(\Phi_P\otimes\overline{\Phi_P}\bigr)\;\le\;2\log k-\frac{1}{k}\,D_{\mathrm b}\bigl(r\,\Vert\,1/k\bigr),
```

and therefore

```math
2\,S_{\min}(\Phi_P)-S_{\min}\bigl(\Phi_P\otimes\overline{\Phi_P}\bigr)\;\ge\;\frac{D_{\mathrm b}(r\,\Vert\,1/k)-2L(c)}{k}.
```

- **One use is controlled by the defect.** On every codeword the error states are nearly orthogonal, so their uniform mixture has entropy close to $\log k$. A rejected input gives the maximally mixed state and does not lower the entropy.
- **Two uses are controlled by the rate.** The maximally entangled state of the code and its complex conjugate passes both code tests. Its output has rank at most $k^2$ and an eigenvalue of at least $r/k$, so its entropy is below $2\log k$ as soon as $r>1/k$.

Compared with $\log k$ per use, one use loses at most $L(c)/k$, and two uses lose at least $D_{\mathrm b}(r\Vert 1/k)/k$. Nonadditivity follows when the second loss exceeds twice the first, that is, when $D_{\mathrm b}(r\Vert 1/k)>2L(c)$. This requires $k \gt r^{-1}e^{2L(c)/r}$, and it holds as soon as $k \gt r^{-1}e^{1+2L(c)/r}$. At a given rate, the criterion therefore needs sufficiently many errors. [Bounds for the binary relative entropy](lean/Numbers.lean#L16) · [Thresholds](lean/Numbers.lean#L40)

Without the assumption $c\le 1$, Theorem 1 still gives $S_{\min}(\Phi_P)\ge \log k-\log(1+C_U(P)^2/k)$.

## The 50-qubit example (Theorem 2)

The code has five stabilizer checks and dimension $2^{45}$ inside a space of dimension $2^{50}$, so its rate is $r=1/32$. There are $k=2^{17}$ equally likely unitary errors. For the selected errors, Lean proves $C_U(P)\le 0.433$.

| Quantity | Value proved in Lean | Declaration |
| --- | --- | --- |
| Code dimension | $2^{45}$ of $2^{50}$, so $r=1/32$ | [`five_check_dimension`](lean/ConstructionCode.lean#L79) |
| Rate against the Hamming bound | $kr=2^{12}$, so the rate is $4096$ times the bound $1/k$ | [`fifty_qubit_uniform_ceiling`](lean/SyndromeBound.lean#L52) |
| Defect | $C_U(P)\le 0.433$ | [`december3_deterministic_channel`](lean/DecemberThree.lean#L24) |
| Rate side of the balance | $0.2291810 \lt D_{\mathrm b}(1/32\Vert 2^{-17}) \lt 0.2291811$ | [`divergence_interval`](lean/Numbers.lean#L73) |
| Defect side of the balance | $0.111286 \lt L(0.433) \lt 0.111287$ | [`loss_interval`](lean/Numbers.lean#L65) |

Hence $D_{\mathrm b}(1/32\Vert 2^{-17})$ exceeds $2L(0.433)$ by more than $0.0066$, and the balance holds. The code and the errors are real, so $\overline{\Phi_P}=\Phi_P$, and the entropy gap of the ordinary tensor square satisfies

```math
2S_{\min}(\Phi_P)-S_{\min}(\Phi_P\otimes\Phi_P)
\;\ge\; \frac{D_{\mathrm b}(1/32\,\Vert\,2^{-17})-2L(0.433)}{2^{17}}
\;>\;4\times10^{-8}\ \text{nats}.
```

Lean places the analytic lower bound in the open interval $(5.040\times10^{-8},5.043\times10^{-8})$ nats. The actual gap is bounded below by that expression. [Exact interval](lean/Numbers.lean#L88)

**Why the defect is small.** On the code, each relative error $U_i^{\dagger}U_j$ acts as the average of 32 unitaries of size $2^{44}$, in the real representation (Lemma 1). This averaging keeps the defect small, although the rate exceeds the Hamming bound by the factor $2^{12}$.

**What this means for the errors.** On every codeword, the square-root measurement finds the error among the $2^{17}$ possible ones with probability at least $1-0.433^2/2^{17}$, which exceeds $1-1.5\times10^{-6}$. In contrast, for every fixed measurement there is a basis codeword on which it finds the error with probability at most $2^{-12}$.

## The gain in communication rate (Corollary 1)

Shor’s extension adds an input register that selects a Pauli operator, which is applied to the output of the channel. For the extension $\widehat\Psi$ of a channel $\Psi$ with output dimension $N$, Lemma 5 states $\chi_{\max}(\widehat\Psi)=\log N-S_{\min}(\Psi)$. An entropy gap is therefore a gain in the Holevo information. The construction is applied to two versions of the 50-qubit channel.

| Version | The channel outputs | Input of the extension | Output of the extension |
| --- | --- | --- | --- |
| Data output | the 50-qubit system | 150 qubits | 50 qubits |
| Label output | the 17-qubit register that records the error | 84 qubits | 17 qubits |

For each of the two Pauli-extended channels $\Lambda$, write $\chi_n=\chi_{\max}(\Lambda^{\otimes n})$. The operational capacity $C(\Lambda)$ in nats per use satisfies

```math
\chi_1+2\times10^{-8}\;<\;\frac{\chi_2}{2}\;\le\;C(\Lambda).
```

The two-use rate is achievable with any positive rate slack and maximal decoding-error tolerance at every sufficiently large blocklength. The proof identifies every tensor power of the Kraus map with the channel in QuAIR’s direct coding theorem, including on entangled inputs. [Coding statement](lean/OperationalPhysical.lean#L35) · [Tensor powers](lean/OperationalChannel.lean#L64) · [Holevo information in bits and nats](lean/OperationalChannelCapacity.lean#L50)

## How the results fit together

```mermaid
flowchart TD
    P1["Proposition 1<br/>what the defect<br/>measures"]
    L1["Lemma 1<br/>the code averages<br/>32 relative errors"]
    L4["Lemma 4<br/>H below 1 gives<br/>defect at most 0.433"]
    L2["Lemma 2<br/>finite lists reproduce<br/>Haar means"]
    L3["Lemma 3<br/>Haar mean of H<br/>is below 2 × 10⁻¹²"]
    T1["Theorem 1<br/>balance of rate and defect<br/>gives nonadditivity"]
    T2["Theorem 2<br/>entropy gap of the<br/>50-qubit channel"]
    L5["Lemma 5<br/>Shor’s extension"]
    C1["Corollary 1<br/>gain in<br/>communication rate"]
    P1 --> L1 --> L4 --> T2
    L2 --> T2
    L3 --> T2
    T1 --> T2
    T2 --> C1
    L5 ---> C1
    classDef main stroke-width:3px
    class T1,T2,C1 main
```

Theorem 1 is the general criterion. Lemmas 1 to 4 show that the selected code and errors satisfy it. Here $H$ is the polynomial of the construction, which tests the relative errors of a candidate array. Lemmas 2 and 3 put its mean below one, the selection rule then produces an array with $H(Q)<1$, and Lemma 4 bounds the defect of this array. Lemma 5 turns the entropy gap of Theorem 2 into Corollary 1.

## Find a numbered result

| Result | Statement verified in Lean | Lean declarations |
| --- | --- | --- |
| Theorem 1 | For a code of rate $r\ge 1/k$, lower bounds on one-use entropy and an upper bound for the channel paired with its complex conjugate imply a strict gap whenever $D_{\mathrm b}(r\Vert1/k)>2L(c)$ and $C_U(P)\le c\le1$. | [`QECPaper.theorem_one`](lean/Letter.lean#L48) |
| Proposition 1 | The defect equals a supremum of operator norms. Zero defect characterizes orthogonal errors and implies the Hamming bound. The quantitative rank bound holds, and each codeword admits a square-root measurement with success at least $1-C_U(P)^2/k$. | [`defect_eq_physical_sup`](lean/SingleDual.lean#L232), [`defect_zero_iff`](lean/SingleOrthogonal.lean#L44), [`hamming_bound_of_defect_zero`](lean/SingleOrthogonal.lean#L84), [`quantitative_hamming_bound`](lean/SingleHamming.lean#L96), [`square_root_measurement_success`](lean/Single.lean#L99), [`deviation_le_defect_sq`](lean/SingleDefect.lean#L19) |
| Lemma 1 | Compression to the code gives the average of 32 relative errors in the real representation. The defect is the corresponding supremum over Hermitian zero-diagonal weights. | [`decoded_compression`](lean/RealCompression.lean#L44), [`physical_defect_of_relative_average`](lean/RealExample.lean#L44) |
| Lemma 2 | Each finite parameter list has positive weights summing to one. For the polynomial $H$ of the construction, the resulting finite mean equals its mean under independent Haar unitaries. | [`uniformList`](lean/OrderedGates.lean#L43), [`betaList`](lean/OrderedGates.lean#L49), [`exact_layer`](lean/GateLayerDesign.lean#L15), [`december3_lists_mean`](lean/DecemberThree.lean#L18) |
| Lemma 3 | The expectation of $H$ over the $32\times 2^{17}$ independent Haar unitaries of size $2^{44}$ is strictly below $2\times10^{-12}$. | [`QECMean.haar_mean`](lean/MeanResult.lean#L15) |
| Lemma 4 | If $H(Q)<1$, the defect of the specified code and errors is at most $0.433$. | [`QECDetector.below_one`](lean/Detector.lean#L15), [`successful_of_objective`](lean/DetectorPhysical.lean#L14) |
| Theorem 2 | The ordered deterministic selection yields the stated defect bound and the strict entropy gap for the ordinary tensor square of the 50-qubit channel. | [`QECPaper.december3_deterministic_channel`](lean/DecemberThree.lean#L24) |
| Lemma 5 | For a unitary family that twirls every output to the maximally mixed state, Shor’s extension obeys $\chi_{\max}(\widehat\Psi)=\log N-S_{\min}(\Psi)$ for output dimension $N$. | [`shor_extension`](lean/FlagBlocks.lean#L102), [`pauli_extension_chi`](lean/PauliHolevo.lean#L47) |
| Corollary 1 | Both Pauli extensions satisfy the operational inequality above, with finite signal ensembles and maximal decoding error. The regularized Holevo limit also satisfies the two-use bound. | [`QECPaper.december3_operational_coding`](lean/OperationalPhysical.lean#L70), [`december3_regularized_rates`](lean/PhysicalCapacity.lean#L52) |

## How the construction specifies the gates

**Rotations and phases.** Each $Q_{a,i}$ acts on $m=2^{44}$ computational-basis coordinates. A *plane rotation* is a two-level unitary mixing adjacent basis coordinates $j$ and $j+1$. A *phase* multiplies one basis coordinate by a unit complex number. A two-level operation on the 44-qubit register can involve many qubits. Counting native one- and two-qubit gates requires a circuit decomposition. The five CNOTs in the reference error act on pairs of physical qubits. For that error each relative factor $Q_{a,1}^{\dagger}Q_{a,1}$ cancels. [Ordered rotation and phase parameters](lean/OrderedGates.lean#L72) · [Reference-error cancellation](lean/Construction.lean#L33)

**Selection rule.** The polynomial $H$ tests the relative errors of a candidate array. The selector visits the manuscript’s finite parameter lists in order. It takes the first candidate whose conditional mean of $H$ is at most the current mean. Lemmas 2 and 3 put the initial mean below one, so the selected array satisfies Lemma 4. Lean checks this argument symbolically and proves that the quantities compared at every prefix are real algebraic numbers. [Test polynomial](lean/DetectorObjective.lean#L40) · [Selected array](lean/OrderedPhysical.lean#L35) · [Conditional mean bound](lean/OrderedGates.lean#L92) · [Algebraic comparisons](lean/ExactComparisons.lean#L24)

**Label-output variant.** The 17-output-qubit variant uses the displayed label channel, which prepares $I_k/k$ on rejection. An implementation must reset the label on this branch. The formalization includes a two-dimensional example in which retaining the coherent label leaves an off-diagonal entry of $1/2$. [Label entropy bounds](lean/TensorLabelMinimum.lean#L106) · [Rejection-branch example](lean/TensorLabel.lean#L51)

## Reproduce the verification

With Git and `elan` installed, run these commands from the repository root. Lake uses the committed toolchain and dependency manifest. For a full checkout on Windows, use a WSL Linux filesystem because an older project directory in this repository contains a colon.

```sh
cd lean_qecc_superadditivity/lean
lake exe cache get
lake build
lake env lean QECCVerification.lean
```

The recorded audit checked **1,896 theorem declarations in 212 project modules**. It checks transitive dependencies and permits only `propext`, `Classical.choice`, and `Quot.sound`. The record also includes independent kernel replays of the main entropy and operational coding results. [Audit entry point](lean/QECCVerification.lean) · [Verification record](lean/verification-log.txt)

The build uses Lean `v4.35.0-rc3` and mathlib commit `c55e6e786f49471c72fbddbec5415808896aec1e`. The project includes quantum-information proofs from QICLean and the 73 QuAIR modules needed for direct coding. [Build notes and licenses](lean/README.md) · [Build configuration](lean/lakefile.toml) · [Dependency manifest](lean/lake-manifest.json) · [QuAIR source revision](lean/QIT/UPSTREAM.md)
