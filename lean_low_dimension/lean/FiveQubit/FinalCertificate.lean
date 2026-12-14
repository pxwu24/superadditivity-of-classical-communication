import FiveQubit.Sectors
import FiveQubit.FinalScalar
import FiveQubit.FinalLift

/-!
# Direct verification conditions for all 625 displacement sectors

The positive witness uses the proposed dyadic factors without a rotation
average. Each sector has its own slack factor and its own test. The proof
below is conditional on the explicitly listed matrix identities and bounds.
No external arrays are read by the kernel.
-/

noncomputable section
namespace FiveQubit.FinalCertificate

open Matrix Finset Gates Tensor
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

abbrev Sector := Site × Site
abbrev Relative := Matrix H4 H4 ℂ
abbrev Signed := Matrix (Site × H4) (Site × H4) ℂ
abbrev Small (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- F is the direct sum of the Gram factors and B is the proposed
change of basis. T transports the coordinates of the mean, difference
and centered four-copy tuple back to the signed space. -/
structure Factors where
  F : Relative
  B : Relative
  T : Signed

def gram (d : Factors) : Relative := d.B * (d.F * d.Fᴴ) * d.Bᴴ

def witness (d : Factors) : Signed :=
  d.T * ((1/5 : ℝ) • Matrix.kroneckerMap (· * ·) (1 : Matrix Site Site ℂ) (gram d)) * d.Tᴴ

/-- No accuracy or unitarity hypothesis on the basis change is needed. -/
theorem witness_psd (d : Factors) : (witness d).PosSemidef := by
  have hg : (gram d).PosSemidef :=
    (posSemidef_self_mul_conjTranspose d.F).mul_mul_conjTranspose_same d.B
  exact (Dual.mean_tensor_psd (ι := Site) hg).mul_mul_conjTranspose_same d.T

def target (d : Factors) : Matrix H5 H5 ℂ :=
  Final.momentOperator W5 + Dual.adj (splitCompressed W5 W4) (witness d)

/-- The residual has the sign A + RR† − 2.26971 I. -/
structure Block (n : ℕ) where
  A : Small n
  R : Small n
  moment : Small n
  contraction : Small n
  residual : Small n
  rounding : Small n

structure Data where
  factors : Factors
  size : Sector → ℕ
  U : (s : Sector) → Matrix H5 (Fin (size s)) ℂ
  block : (s : Sector) → Block (size s)

/-- Conditions on a single actual block. Operator norms are Euclidean. -/
structure BlockChecks {n : ℕ} (b : Block n) : Prop where
  dimension : n ≤ 195
  hermitian : b.A.IsHermitian
  residual_identity :
    b.A + b.R * b.Rᴴ - (2.26971 : ℝ) • 1 =
      b.moment + b.contraction + b.residual + b.rounding
  moment : ‖b.moment‖ ≤ 0.0000001
  contraction : ‖b.contraction‖ ≤ 0.0000002
  real_part : ∀ i j, |(b.residual i j).re| ≤ 1 / 2^35
  imag_part : ∀ i j, |(b.residual i j).im| ≤ 1 / 2^35
  rounding : ‖b.rounding‖ ≤ 0.000000001

/-- All 625 labels are tested. Coverage is relative to the exact
displacement projectors, whose resolution is proved in Sectors. -/
structure Checks (d : Data) : Prop where
  covers : ∀ s, d.U s * (d.U s)ᴴ = Sectors.proj s.1 s.2
  intertwines : ∀ s, target d.factors * d.U s = d.U s * (d.block s).A
  tests : ∀ s, BlockChecks (d.block s)

theorem residual_norm {n : ℕ} {b : Block n} (h : BlockChecks b) :
    ‖b.residual‖ ≤ 0.000000012 := by
  have entry (i j : Fin n) : ‖b.residual i j‖ ≤ 2 / 2^35 := by
    calc
      _ ≤ |(b.residual i j).re| + |(b.residual i j).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 / 2^35 + 1 / 2^35 := add_le_add (h.real_part i j) (h.imag_part i j)
      _ = _ := by norm_num
  apply Dual.opNorm_of_sq_sum (by norm_num)
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ((2:ℝ)/2^35)^2 :=
      sum_le_sum (fun i _ => sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (entry i j) 2)
    _ ≤ 195 * (195 * ((2:ℝ)/2^35)^2) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn : (n : ℝ) ≤ 195 := by exact_mod_cast h.dimension
      gcongr
    _ ≤ _ := by norm_num

/-- The four errors together cost at most 313 parts in a billion. -/
theorem error_budget {n : ℕ} {b : Block n} (h : BlockChecks b) :
    ‖b.A + b.R * b.Rᴴ - (2.26971 : ℝ) • 1‖ ≤ 0.000000313 := by
  rw [h.residual_identity]
  linarith only [h.moment, h.contraction, residual_norm h, h.rounding,
    norm_add_le b.moment b.contraction,
    norm_add_le (b.moment + b.contraction) b.residual,
    norm_add_le (b.moment + b.contraction + b.residual) b.rounding]

theorem block_bound {n : ℕ} {b : Block n} (h : BlockChecks b) :
    ((2.269711 : ℝ) • (1 : Small n) - b.A).PosSemidef := by
  have hg := posSemidef_self_mul_conjTranspose b.R
  have he : (b.A + b.R * b.Rᴴ - (2.26971 : ℝ) • 1).IsHermitian :=
    (h.hermitian.add hg.isHermitian).sub
      (PosSemidef.one.smul (by norm_num : (0:ℝ) ≤ 2.26971)).isHermitian
  have hb := (error_budget h).trans (by norm_num : (0.000000313 : ℝ) ≤ 0.000001)
  have ht := sub_le_iff_le_add.mp (Dual.order_of_norm he hb)
  rw [← add_smul, show (0.000001 : ℝ) + 2.26971 = 2.269711 by norm_num] at ht
  exact Matrix.le_iff.mp (le_trans (le_add_of_nonneg_right hg.nonneg) ht)

theorem full_resolution {d : Data} (h : Checks d) : ∑ s, d.U s * (d.U s)ᴴ = 1 := by
  calc
    _ = ∑ s : Sector, Sectors.proj s.1 s.2 * (Sectors.proj s.1 s.2)ᴴ := by
      apply sum_congr rfl
      intro s _
      rw [h.covers, Sectors.proj_star, Sectors.orthogonal, ite_eq_left rfl]
    _ = 1 := Sectors.resolution

/-- A uniform bound on all blocks gives the same bound on the full space. -/
theorem full_bound {d : Data} (h : Checks d) :
    ((2.269711 : ℝ) • (1 : Matrix H5 H5 ℂ) - target d.factors).PosSemidef := by
  exact Dual.sector_bound (n := fun s => Fin (d.size s)) (id : Sector → Sector)
    d.U (fun s => (d.block s).A) (full_resolution h) h.intertwines
    (fun s => block_bound (h.tests s))

theorem certify {d : Data} (h : Checks d) : Final.DualInequality :=
  ⟨witness d.factors, witness_psd _, full_bound h⟩

/-- The only computational premise required by the main result. It refers
to all feasible states of the concrete, unrounded SDP. -/
def SDPBound : Prop :=
  ∀ X : Matrix H5 H5 ℂ, X.PosSemidef → X.trace = 1 →
    (Dual.J (splitCompressed W5 W4) X).PosSemidef →
    (Final.momentOperator W5 * X).trace.re ≤ 2.269711

theorem from_dual (h : Final.DualInequality) : SDPBound :=
  Final.sdp_bound h

theorem of_sdp (h : SDPBound) (ρ : State Site) :
    0.805289 ≤ avgS (single ρ) := by
  apply pure_suffices _ ρ
  intro x hx
  obtain ⟨v,b,hv,ht,hval⟩ := Final.explicit_fits x hx
  have hm := h _ (Dual.projector_psd v) hv (Dual.product_feasible ht)
  rw [← hval] at hm
  let a := single (vectorState x hx)
  have hs := mean_mono (fun t => Final.scalar (a t))
  rw [mean_const, mean_add] at hs
  unfold avgS
  dsimp only [a] at hs
  linarith only [hs,hm]

theorem mean_entropy {d : Data} (h : Checks d) (ρ : State Site) :
    0.805289 ≤ avgS (single ρ) := of_sdp (from_dual (certify h)) ρ

end FiveQubit.FinalCertificate
#print axioms FiveQubit.FinalCertificate.witness_psd
#print axioms FiveQubit.FinalCertificate.full_bound
#print axioms FiveQubit.FinalCertificate.of_sdp
#print axioms FiveQubit.FinalCertificate.mean_entropy
