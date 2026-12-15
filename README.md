# Superadditivity of classical communication
This repository collects Lean proofs and Python code for the following papers.

| Paper | Available files |
| --- | --- |
| [arXiv:2607.15210](https://arxiv.org/abs/2607.15210) | [Lean proofs and Python certificates](./lean_arXiv_2607.15210/readme.md) |
| [arXiv:2608.25961](https://arxiv.org/abs/2608.25961) | [Python reproducibility code](./reproduce_numerics.py) |
| [arXiv:2609.26743](https://arxiv.org/abs/2609.26743) | [Lean proofs and Python certificates](./lean_arXiv%3A2609.26743/README.md) |
| [arXiv:2612.06131](https://arxiv.org/abs/2612.06131) | [Lean proofs and result guide](./lean_arXiv_2612.06131/README.md) |
| [arXiv:2612.22733](https://arxiv.org/abs/2612.22733) · Low dimensional constructions to superadditivity of classical communication over quantum channels | [Five-qubit example, proof guide and verification](./lean_low_dimension/README.md) |

**Five input qubits suffice.** Hao-Chung Cheng, Benjamin Lovitz and Peixue Wu give an explicit $\Phi:M_{32}\to M_{30}$ for which entangling inputs in pairs improves the classical communication rate by more than **0.000822 bits per use** over the best product-state rate. [See the channel and decoder](./lean_low_dimension/README.md#the-five-qubit-channel) or [run the NumPy example](./lean_low_dimension/example.py).

For arXiv:2609.26743, the Lean project formalizes all the results, including the Supplement and the main
theorem of *Explicit channels with unbounded gains in classical communication
using entangled inputs*.

For arXiv:2608.25961, the linked file currently provides a Python numerical reproducibility code.

For arXiv:2607.15210, the block-modified strong-convergence statement is now
proved, including the limiting law, affine operator-norm convergence, and weak
spectral convergence for arbitrary admissible rank sequences. The paper's
random-channel limits and finite-channel existence results no longer assume
this theorem. See the [proof guide](lean_arXiv_2607.15210/lean/CONVERGENCE.md)
and [verification records](lean_arXiv_2607.15210/lean/verification/README.md).

## Citation

For the Lean verification of arXiv:2609.26743, use:

```bibtex
@misc{wu_lean_2609_26743,
  author       = {Wu, Peixue},
  title        = {{Lean verification for explicit channels with unbounded gains in classical communication using entangled inputs}},
  howpublished = {\href{https://github.com/pxwu24/superadditivity-of-classical-communication/tree/5f4ddefcb814141acdf2a8957beb4f7c7382e86d/lean_arXiv:2609.26743}{Github Repository}}
}
```

Load `\usepackage{hyperref}` in your LaTeX preamble. The bibliography displays
only the clickable label “Github Repository”; the link identifies a fixed
code snapshot without printing its URL or commit hash.
