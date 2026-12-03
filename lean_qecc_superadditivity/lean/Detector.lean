import DetectorWeightBound
import DetectorSpectrum
import DetectorInstance
import RealChannel

open Matrix Finset QECVerification QECReal MeasureTheory Metric
open scoped Matrix Matrix.Norms.L2Operator BigOperators
noncomputable section
namespace QECDetector
variable {α κ : Type*} [Fintype α] [Fintype κ] [LinearOrder κ] [Nontrivial κ]

/-- Lemma 4, with the two exact sphere measures and the actual matrix-valued
test of the supplied manuscript. The proof uses conditional Jensen on the
top-eigenvector cap, keeping the published numerical constants. -/
theorem below_one {m : ℕ} (hm : m=2^44) (Q : α → κ → unitary (Matrix (Fin m) (Fin m) ℂ))
    (hh : objective Q < 1) :
    sSup (Set.range (fun W : {W : Matrix κ κ ℂ // admissible W} =>
      ‖weighted (relativeAverage Q) W.val‖)) ≤ 0.433 := by
  cases m with
  | zero => norm_num at hm
  | succ n =>
    apply detector_from_inner Q (by simp) _ hh
    intro C w high lo hi tr
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at tr
    simpa [innerMoment] using
      spectral_detector hm (testMatrix Q w.val) (testMatrix_hermitian Q w.val) high lo hi tr

/-- The physical 50-qubit channel built from any unitary array passing
the deterministic objective test has the claimed tensor-square entropy gap. -/
theorem square_gap_of_below_one (Q : QECReal.ArrayQ) (h : objective Q < 1) :
    QECNumbers.gapBound ≤ circuitGap Q physicalFlip physicalFlip_isometry ∧
      4/10^8 < circuitGap Q physicalFlip physicalFlip_isometry :=
  explicit_square_gap Q (below_one (by rfl) Q h)

#print axioms below_one
#print axioms square_gap_of_below_one
end QECDetector
