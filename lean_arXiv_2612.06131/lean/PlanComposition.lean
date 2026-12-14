import OrderedGates
import ConstructionPolynomial
import Mathlib.MeasureTheory.Integral.Prod

/-! Composition of exact finite circuit plans against independent
continuous probability laws. The plans keep the literal digit order. -/
namespace QECC.Construction
open Finset MeasureTheory MvPolynomial
noncomputable section

def avgC (ls : List GateList) (f : Digits ls → ℂ) : ℂ := ∑ d, (leafWeight ls d : ℂ) * f d

theorem avgC_nil (f : Digits [] → ℂ) : avgC [] f = f () := by
  change (∑ d : Unit, (1:ℂ)*f d) = _
  rw [Fintype.sum_unique,one_mul]

theorem avgC_cons (g : GateList) (ls : List GateList) (f : Digits (g::ls) → ℂ) :
    avgC (g::ls) f = ∑ i, (g.weight i:ℂ)*avgC ls (fun d => f (i,d)) := by
  change (∑ d : Fin (g.last+1) × Digits ls, ((g.weight d.1 * leafWeight ls d.2 : ℝ):ℂ) * f d) = _
  simp [avgC,Fintype.sum_prod_type,mul_assoc,Finset.mul_sum]

theorem avgC_split (ls rs : List GateList) (f : Digits ls → Digits rs → ℂ) :
    avgC (ls++rs) (fun d => let s := splitDigits ls rs d; f s.1 s.2) =
      avgC ls (fun x => avgC rs (f x)) := by
  induction ls with
  | nil => rw [avgC_nil]; rfl
  | cons g ls ih =>
    change avgC (g::(ls++rs)) _ = avgC (g::ls) _
    rw [avgC_cons,avgC_cons]
    exact sum_congr rfl fun i _ => congrArg ((g.weight i:ℂ)*·) (ih (fun x y => f (i,x) y))

def planAvg {A : Type} (p : Plan A) (f : A → ℂ) := avgC p.lists (f ∘ p.read)

theorem pair_average {A B : Type} (p : Plan A) (q : Plan B) (f : A×B → ℂ) :
    planAvg (pairPlan p q) f = planAvg p (fun x => planAvg q (fun y => f (x,y))) :=
  avgC_split p.lists q.lists (fun x y => f (p.read x,q.read y))

theorem real_average {A : Type} (p : Plan A) (f : A → ℝ) :
    planAvg p (fun x => (f x:ℂ)) = ((listMean p.lists (f ∘ p.read):ℝ):ℂ) := by
  simp [planAvg,avgC,listMean_eq_sum,Function.comp_def]

def ExactPlan {X σ : Type} [MeasurableSpace X] (p : Plan X) (μ : Measure X)
    (coordinates : X → σ → ℂ) (D : ℕ) : Prop :=
  ∀ f : MvPolynomial σ ℂ, f.totalDegree ≤ D →
    planAvg p (fun x => eval (coordinates x) f) = ∫ x, eval (coordinates x) f ∂μ

/-- Propagate scalar quadrature to any separate degree-bounded sections.
This applies when the map below multiplies independent circuit matrices. -/
theorem pair_sections_exact {X Y σ τ : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Plan X) (q : Plan Y) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : X → σ → ℂ) (b : Y → τ → ℂ) (D : ℕ)
    (hp : ExactPlan p μ c D) (hq : ExactPlan q ν b D)
    (f : X×Y → ℂ) (h : Integrable f (μ.prod ν)) (hi : ∀ x, Integrable (fun y => f (x,y)) ν)
    (left : ∀ y, ∃ s : MvPolynomial σ ℂ, s.totalDegree ≤ D ∧ ∀ x, eval (c x) s = f (x,y))
    (right : ∀ x, ∃ s : MvPolynomial τ ℂ, s.totalDegree ≤ D ∧ ∀ y, eval (b y) s = f (x,y)) :
    planAvg (pairPlan p q) f = ∫ z, f z ∂μ.prod ν := by
  have hr (x : X) : planAvg q (fun y => f (x,y)) = ∫ y, f (x,y) ∂ν := by
    obtain ⟨s,hs,he⟩ := right x
    simpa only [← he] using hq s hs
  have hl (y : Y) : planAvg p (fun x => f (x,y)) = ∫ x, f (x,y) ∂μ := by
    obtain ⟨s,hs,he⟩ := left y
    simpa only [← he] using hp s hs
  rw [pair_average,integral_prod_symm _ h]
  simp_rw [hr,← hl]
  change (∑ u, (leafWeight p.lists u:ℂ) * ∫ y, f (p.read u,y) ∂ν) = ∫ y, ∑ u, (leafWeight p.lists u:ℂ) * f (p.read u,y) ∂ν
  rw [integral_finsetSum _ (fun u _ => (hi (p.read u)).const_mul _)]
  simp_rw [integral_const_mul]

#print axioms pair_sections_exact
end
end QECC.Construction
