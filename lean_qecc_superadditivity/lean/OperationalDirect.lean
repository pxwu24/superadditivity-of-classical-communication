import QIT.Coding.Classical.HSWDirect.RegularizedAssembly
import OperationalBound
import Mathlib.Tactic

noncomputable section
namespace QECOperational
open QIT
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Nonempty A] [Nonempty B]

/-- Every normalized block Holevo rate admits codes at every positive
rate slack and maximal-error tolerance. -/
theorem achievable_block_rate (N : QIT.Channel A B) (k : ℕ) (hk : 0 < k) :
    QIT.Channel.IsAchievableClassicalRate.{0,0,0} N (QIT.Channel.blockHolevoInformation.{0,0,0} N k / k) := by
  have reg : QIT.Channel.blockHolevoInformation.{0,0,0} N k / k ≤
      QIT.Channel.regularizedHolevoInformation.{0,0,0} N :=
    le_csSup (QIT.Channel.regularizedHolevoRateValues_bddAbove N) ⟨k,hk,rfl⟩
  intro δ hδ ε hε
  let R := QIT.Channel.blockHolevoInformation.{0,0,0} N k / k
  have strict : R - δ/2 < QIT.Channel.regularizedHolevoInformation.{0,0,0} N := by
    dsimp only [R]; linarith
  have direct := QIT.Channel.hsw_regularizedHolevoInformation_direct.{0,0,0,0} N _ strict
  have code := direct (δ/2) (half_pos hδ) ε hε
  rwa [show R - δ / 2 - δ / 2 = R - δ by ring] at code

/-- The normalized Holevo information of each nonempty finite block is a
lower bound on the operational, maximal-error coding capacity, in bits. -/
theorem block_rate_le_coding_capacity (N : QIT.Channel A B) (k : ℕ) (hk : 0 < k) :
    QIT.Channel.blockHolevoInformation.{0,0,0} N k / k ≤ QIT.Channel.classicalCapacity.{0,0,0} N :=
  le_csSup (QECC.Operational.achievable_bdd N) (achievable_block_rate N k hk)

#print axioms block_rate_le_coding_capacity
end QECOperational
