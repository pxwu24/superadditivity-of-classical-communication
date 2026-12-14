"""The five-qubit channel and its two-use inputs (Letter, Eqs. 2-4 and 37).

Run with Python and NumPy. All checks here use floating point. For the exact
finite calculations use verification/check.py --elementary.
"""

from collections import Counter
from itertools import product

import numpy as np

F = range(5)
OMEGA = np.exp(2j * np.pi / 5)


def kraus():
    """Return the 60 matrices in the order K[i,u], then K[i,u] @ R."""
    y, h = np.indices((5, 5))
    J = OMEGA ** ((2 * (y*y + y*h + h*h)) % 5) / np.sqrt(5)
    R = np.zeros((32, 32))
    R[:7, 25:] = np.eye(7)
    K = np.zeros((6, 5, 30, 32), dtype=complex)
    for i in range(6):
        power = np.linalg.matrix_power(J, i)
        for u, r, h in product(F, repeat=3):
            row = 5*i + (r-u) % 5
            K[i, u, row, 5*r+h] = power[(r+u) % 5, h] / np.sqrt(6)
    K = K.reshape(30, 30, 32)
    return np.concatenate((K, K @ R))


def phi(rho):
    """Apply the channel to a 32 by 32 density matrix."""
    K = kraus()
    return (K @ rho @ K.conj().transpose(0, 2, 1)).sum(axis=0)


def message(m=0, n=0):
    """Coefficient matrix on the two labeled subspaces. The seed is message(0, 0)."""
    r, h, t, k = np.indices((5, 5, 5, 5))
    phase = (r*k + 2*h*t + n*r - m*k) % 5
    return (OMEGA ** phase).reshape(25, 25) / 25


def splittings(K):
    """Recover U_i with row labels (b,u) from the active Kraus operators."""
    for i in range(6):
        block = K[5*i:5*i+5, 5*i:5*i+5, :25]  # u, b, input
        yield np.sqrt(6) * block.transpose(1, 0, 2).reshape(25, 25)


def conditional_spectra(U, X):
    """Nonzero eigenvalues of the retained pair, given each pair of flags."""
    for i, j in product(range(6), repeat=2):
        # X contains ket amplitudes, so the action on the right is a transpose.
        A = (U[i] @ X @ U[j].T).reshape(5, 5, 5, 5)  # b, u, b', u'
        A = A.transpose(0, 2, 1, 3).reshape(25, 25)
        values = np.linalg.svd(A, compute_uv=False)**2
        yield (i, j), values[values > 1e-12]


def main():
    K = kraus()
    np.testing.assert_allclose(sum(A.conj().T @ A for A in K), np.eye(32), rtol=0, atol=1e-12)
    print(f"{len(K)} Kraus matrices, each 30 x 32. Completeness check passed.")
    U = list(splittings(K))
    examples = [
        ("Ordinary Bell input", np.eye(25)/5, lambda i, j: 1 if (i+j) % 6 == 0 else 25),
        ("Omega_2", message(), lambda i, j: 5),
    ]
    for name, X, expected_rank in examples:
        ranks, entropies = Counter(), []
        for (i, j), p in conditional_spectra(U, X):
            rank = expected_rank(i, j)
            np.testing.assert_allclose(p, np.full(rank, 1/rank), rtol=0, atol=1e-12)
            ranks[len(p)] += 1
            entropies.append(-p @ np.log(p))
        print(f"{name} | flag pairs by rank {dict(sorted(ranks.items()))} | "
              f"mean conditional entropy {np.mean(entropies):.9f} nats")


if __name__ == "__main__":
    main()
