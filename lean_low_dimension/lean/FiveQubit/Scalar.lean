import FiveQubit.Simplex
import FiveQubit.Triple
import FiveQubit.Counts
import FiveQubit.Cubic
import FiveQubit.BernsteinBound
import FiveQubit.State

/-! Appendix A and Eq. (23). The minimum exists on the closed simplex.
Two product perturbations contradict minimality at three distinct positive
probabilities. The smaller class is covered by exact polynomial certificates. -/
noncomputable section
open Finset Real
namespace FiveQubit.Simplex

theorem at_most_two {p : Fin 5 → ℝ} (hp : feasible p)
    (hmin : ∀ r, feasible r → score p ≤ score r) :
    ¬∃ i j k, 0 < p i ∧ p i < p j ∧ p j < p k := by
  rintro ⟨i,j,k,hi,hij,hjk⟩
  obtain ⟨d,e,hs⟩ := split_five (ne_of_apply_ne p hij.ne)
    (ne_of_apply_ne p (hij.trans hjk).ne) (ne_of_apply_ne p hjk.ne)
  have ht := (hs p).symm.trans hp.2
  obtain ⟨l,m,n,u,v,w,hl,hm,hn,hu,hv,hw,h1,h2,h3,h4,h5,h6⟩ :=
    Triple.exists_perturbation hi hij hjk
  have hleft := hmin _ (tuple_feasible hl hm hn (hp.1 d) (hp.1 e) (by rw [h1,ht]))
  have hright := hmin _ (tuple_feasible hu hv hw (hp.1 d) (hp.1 e) (by rw [h3,ht]))
  rw [score_split p hs, tuple_score] at hleft hright
  have hmid := Cubic.midpoint (d:=p d) (e:=p e) hi (hi.trans hij) ((hi.trans hij).trans hjk)
    hl hm hn hu hv hw h1 h2 h3 h4 h5 h6
  linarith only [hleft,hright,hmid]

theorem scalar (p : Fin 5 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    2.84849 ≤ score p := by
  obtain ⟨q,hq,hmin⟩ := exists_minimum p ⟨hp,hs⟩
  apply le_trans _ (hmin p ⟨hp,hs⟩)
  obtain ⟨n,m,x,y,hn,hm,hnm,hx,hxy,hf⟩ :=
    Counts.two_values hq.1 hq.2 (at_most_two hq hmin)
  have hsum : (n:ℝ)*x + (m:ℝ)*y = 1 := (hf (fun z => z) rfl).symm.trans hq.2
  have h := Bernstein.twoValue n m hn hm hnm x y hx hxy hsum
  rw [show (2.84849:ℝ) = 284849 / 100000 by norm_num]
  unfold score moment
  dsimp
  rw [hf negMulLog negMulLog_zero, hf (fun z => z^2) (by norm_num),
     hf (fun z => z^3) (by norm_num), hf (fun z => z^4) (by norm_num),
     hf (fun z => z^5) (by norm_num)]
  exact h

/-- The scalar certificate applies to the actual eigenvalues of arbitrary
complex density matrices of dimension five. -/
theorem entropy_moment {I : Type} [Fintype I] [DecidableEq I] (h : Fintype.card I = 5)
    (ρ : State I) : 2.84849 ≤ ρ.entropy + moment ρ.eig := by
  let e := (Fintype.equivFinOfCardEq h).symm
  have hs : ∑ i, ρ.eig (e i) = 1 := (Equiv.sum_comp e ρ.eig).trans ρ.eig_sum
  have h0 := scalar (ρ.eig ∘ e) (fun i => ρ.eig_nonneg _) hs
  have key (f : ℝ → ℝ) : (∑ i, f (ρ.eig (e i))) = ∑ i, f (ρ.eig i) :=
    Equiv.sum_comp e (f ∘ ρ.eig)
  unfold score moment at h0
  dsimp only [Function.comp_apply] at h0
  rw [key negMulLog, key (fun z => z^2), key (fun z => z^3),
    key (fun z => z^4), key (fun z => z^5)] at h0
  exact h0

end FiveQubit.Simplex

#print axioms FiveQubit.Simplex.entropy_moment
