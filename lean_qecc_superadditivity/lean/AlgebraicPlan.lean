import AlgebraicEntries
import OrderedPhysical
import GateLocalRules

namespace QECC.Algebraic
open Matrix Finset QECC.Construction QECC.ColumnLaw
open scoped Matrix
noncomputable section

def Valid {X : Type} (p : Plan X) (S : X → Prop) : Prop :=
  (∀ g ∈ p.lists, ∀ i,g.weight i ∈ numbers ℝ) ∧ ∀ d,S (p.read d)

theorem map_valid {X Y : Type} {p : Plan X} {S : X → Prop} {T : Y → Prop} (f : X → Y)
    (h : Valid p S) (g : ∀ x,S x → T (f x)) : Valid (mapPlan p f) T :=
  ⟨h.1,fun d => g _ (h.2 d)⟩
theorem pair_valid {X Y : Type} {p : Plan X} {q : Plan Y} {S : X → Prop} {T : Y → Prop}
    (h : Valid p S) (g : Valid q T) : Valid (pairPlan p q) (fun z => S z.1 ∧ T z.2) := by
  refine ⟨fun l hl i => ?_,fun d => ⟨h.2 _,g.2 _⟩⟩
  rcases List.mem_append.mp hl with hh|hh
  · exact h.1 l hh i
  · exact g.1 l hh i
theorem tab_valid {X : Type} (n : ℕ) (p : Fin n → Plan X) (S : Fin n → X → Prop)
    (h : ∀ i, Valid (p i) (S i)) : Valid (tabPlan n p) (fun z => ∀ i,S i (z i)) := by
  induction n with
  | zero => exact ⟨by simp [tabPlan,purePlan],fun _ i => i.elim0⟩
  | succ n ih =>
    apply map_valid _ (pair_valid (h 0) (ih (Fin.tail p) (Fin.tail S) (fun i => h i.succ)))
    intro z hz i
    exact Fin.cases hz.1 hz.2 i

private theorem uniform_alg (n : ℕ) (i) : (uniformList n).weight i ∈ numbers ℝ := by
  exact (numbers ℝ).inv_mem ((numbers ℝ).add_mem (isAlgebraic_natCast n) (numbers ℝ).one_mem)
private theorem phase_valid (N : ℕ) : Valid (phasePlan N) (fun t => cis t ∈ numbers ℂ) := by
  constructor
  · intro g hg i
    have eq : g=uniformList (2*N) := List.mem_singleton.mp hg
    subst g; exact uniform_alg _ _
  · intro d
    change cis (2*Real.pi*(d.1.val:ℝ)/(2*(N:ℝ)+1)) ∈ numbers ℂ
    have he : (2*(N:ℝ)+1) = ((2*N+1:ℕ):ℝ) := by push_cast; ring
    rw [he, ← phaseDigit,phaseDigit_cis]
    exact algebraic_fourier_node _ _ (by omega)
private theorem sign_valid : Valid signPlan (fun _ => True) :=
  ⟨fun g hg => List.mem_singleton.mp hg ▸ uniform_alg 1,fun _ => trivial⟩
def goodZ (z : ℝ) : Prop := z ∈ Set.Icc (0:ℝ) 1 ∧ Real.sqrt z ∈ numbers ℝ ∧ Real.sqrt (1-z) ∈ numbers ℝ
private theorem beta_valid (N j : ℕ) (h : j<2*N+1) : Valid (betaPlan N j h) goodZ := by
  constructor
  · intro g hg i
    have eq : g=betaList N j h := List.mem_singleton.mp hg
    subst g
    exact algebraic_weights N (2*N+1) i.val j
  · intro d
    let t := nodeAngle (2*N+1) d.1.val
    exact ⟨⟨by change 0≤(1+Real.cos t)/2; linarith [Real.neg_one_le_cos t],
      by change (1+Real.cos t)/2≤1; linarith [Real.cos_le_one t]⟩,
      algebraic_rotation_entries (2*N+1) d.1.val⟩

/-- Every actual finite phase is algebraic as a unit-circle coordinate. -/
theorem printed_phase_algebraic (N : ℕ) (d : Digits (phasePlan N).lists) :
    cis ((phasePlan N).read d) ∈ numbers ℂ := (phase_valid N).2 d

theorem printed_sign_algebraic (d : Digits signPlan.lists) :
    signR (signPlan.read d) ∈ numbers ℝ := by
  cases signPlan.read d <;> simp [signR]

/-- The sampled fraction and both entries used before the sign choices
are algebraic at every printed node. -/
theorem printed_fraction_algebraic (N j : ℕ) (h : j<2*N+1) (d : Digits (betaPlan N j h).lists) :
    let z := (betaPlan N j h).read d
    z ∈ numbers ℝ ∧ Real.sqrt z ∈ numbers ℝ ∧ Real.sqrt (1-z) ∈ numbers ℝ := by
  exact ⟨algebraic_fraction (2*N+1) d.1.val,((beta_valid N j h).2 d).2⟩

theorem layer_valid (N n : ℕ) (h : n≤2*N+1) :
    Valid (layerPlan N n h) (fun p => entriesIn (sampleLayer n p : Mat (n+1))) := by
  unfold layerPlan
  apply map_valid _ (pair_valid (tab_valid _ _ _ (fun i => beta_valid _ _ _))
    (pair_valid (tab_valid _ _ _ (fun _ => pair_valid sign_valid sign_valid))
      (tab_valid _ _ _ (fun _ => phase_valid N))))
  intro p hp
  exact sample _ (fun i => (hp.1 i).1) (fun i => (hp.1 i).2.1) (fun i => (hp.1 i).2.2) hp.2.2

theorem circuit_valid (N n : ℕ) (h : n≤2*N+1) :
    Valid (circuitPlan N n h) (fun z => entriesIn (construct n (toCircuitParameters n z) : Mat (n+1))) := by
  induction n with
  | zero => exact layer_valid N 0 h
  | succ n ih =>
    have hh := pair_valid (layer_valid N (n+1) h) (ih (by omega))
    refine ⟨hh.1,fun d => ?_⟩
    obtain ⟨left,right⟩ := hh.2 d
    exact matrix_mul left ((embed_finComplement _).symm ▸ embed right)
theorem printed_valid :
    Valid printedPhysical (fun q => ∀ a i, entriesIn (q a i).val) := by
  let p := physicalPlan fejerIndex topLevel printed_support
  have hp : Valid p (fun U => entriesIn U.val) :=
    map_valid _ (circuit_valid fejerIndex topLevel printed_support) (fun _ h => h)
  exact map_valid _ (tab_valid 32 _ _ fun _ => tab_valid (2^17) _ _ fun _ => hp)
    (fun _ h a i => h (orderedControls a) i)

theorem mean_algebraic (ls : List GateList) (h : ∀ g ∈ ls,∀ i,g.weight i ∈ numbers ℝ)
    (f : Digits ls → ℝ) (hf : ∀ d,f d ∈ numbers ℝ) : listMean ls f ∈ numbers ℝ := by
  induction ls with
  | nil => exact hf ()
  | cons g ls ih =>
    exact (numbers ℝ).sum_mem fun i _ => (numbers ℝ).mul_mem (h g (by simp) i)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _ (fun d => hf (i,d)))

#print axioms printed_valid
end
end QECC.Algebraic
