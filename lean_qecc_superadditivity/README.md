# Lean proofs for *Constructive examples of superadditivity of classical communication via quantum error correcting codes*

This project formalizes the two theorems, five lemmas, proposition, and corollary in Peixue Wu’s December 3, 2026 manuscript. Its main theorem proves a minimum-output entropy gap for the specific 50-qubit channel selected by the construction. The operational corollary gives a guaranteed gain in classical communication rate from two uses of its Pauli extension. Both declarations have no hypotheses. [Theorem 2](lean/DecemberThree.lean#L24) · [Corollary 1](lean/OperationalPhysical.lean#L70)

## The quantitative result

The code has five stabilizer checks and dimension $2^{45}$ inside a space of dimension $2^{50}$, so its rate is $r=1/32$. The channel $\Phi_P$ tests membership in the code, applies one of $k=2^{17}$ equally likely unitary errors on acceptance, and prepares the maximally mixed state on rejection. The defect $C_U(P)$ is the worst-case Hilbert–Schmidt distance from the identity of the Gram matrix of the error states on a codeword. For the selected errors, Lean proves $C_U(P)\le 0.433$. With natural logarithms, the resulting entropy gap satisfies

$$
2S_{\min}(\Phi_P)-S_{\min}(\Phi_P\otimes\Phi_P)
\;\ge\; \frac{D_{\mathrm b}(1/32\,\Vert\,2^{-17})-2L(0.433)}{2^{17}}
\;>\;4\times10^{-8}\ \text{nats}.
$$

Here $D_{\mathrm b}$ is binary relative entropy and $L(c)=c+(1-c)\log(1-c)$. Lean places the analytic lower bound in the open interval $(5.040\times10^{-8},\,5.043\times10^{-8})$ nats. The actual gap is bounded below by that expression. [Code dimension](lean/ConstructionCode.lean#L79) · [Exact interval](lean/Numbers.lean#L88)

For each of the two Pauli-extended channels $\Lambda$, write $\chi_n=\chi_{\max}(\Lambda^{\otimes n})$. The data-output version has 150 input and 50 output qubits. The label-output version has 84 input and 17 output qubits. For each channel, the operational capacity $C(\Lambda)$ in nats per use satisfies

$$
\chi_1+2\times10^{-8}<\frac{\chi_2}{2}\le C(\Lambda).
$$

The two-use rate is achievable with any positive rate slack and maximal decoding-error tolerance at every sufficiently large blocklength. The proof identifies every tensor power of the Kraus map with the channel in QuAIR’s direct coding theorem, including on entangled inputs. [Coding statement](lean/OperationalPhysical.lean#L35) · [Tensor powers](lean/OperationalChannel.lean#L64) · [Holevo information in bits and nats](lean/OperationalChannelCapacity.lean#L50)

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

Each $Q_{a,i}$ acts on $m=2^{44}$ computational-basis coordinates. A *plane rotation* is a two-level unitary mixing adjacent basis coordinates $j$ and $j+1$. A *phase* multiplies one basis coordinate by a unit complex number. A two-level operation on the 44-qubit register can involve many qubits. Counting native one- and two-qubit gates requires a circuit decomposition. The five CNOTs in the reference error act on pairs of physical qubits. For that error each relative factor $Q_{a,1}^{\dagger}Q_{a,1}$ cancels. [Ordered rotation and phase parameters](lean/OrderedGates.lean#L72) · [Reference-error cancellation](lean/Construction.lean#L33)

The polynomial $H$ tests the relative errors of a candidate array. The selector visits the manuscript’s finite parameter lists in order. It takes the first candidate whose conditional mean of $H$ is at most the current mean. Lemmas 2 and 3 put the initial mean below one, so the selected array satisfies Lemma 4. Lean checks this argument symbolically and proves that the quantities compared at every prefix are real algebraic numbers. [Test polynomial](lean/DetectorObjective.lean#L40) · [Selected array](lean/OrderedPhysical.lean#L35) · [Conditional mean bound](lean/OrderedGates.lean#L92) · [Algebraic comparisons](lean/ExactComparisons.lean#L24)

The 17-output-qubit variant uses the displayed label channel, which prepares $I_k/k$ on rejection. An implementation must reset the label on this branch. The formalization includes a two-dimensional example in which retaining the coherent label leaves an off-diagonal entry of $1/2$. [Label entropy bounds](lean/TensorLabelMinimum.lean#L106) · [Rejection-branch example](lean/TensorLabel.lean#L51)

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
