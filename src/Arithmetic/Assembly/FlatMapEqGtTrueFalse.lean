import Arithmetic.Assembly.Transfer
import Arithmetic.Assembly.Lemmas2
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.ZeroLeLogPlusDiv
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.EqGtEqEqGtMap
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.FieldEvalValueTrueAtom
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.Lemmas

noncomputable section
namespace Arithmetic2.Assembly
open CoreLib E
open CoreLib.JetTheory (Term ZeroZero2)
open CoreLib.JetTheory.TransferProp (numAtoms)

private theorem map_sum_le_map {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem le_sum : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (le_sum l x hx).trans (Nat.le_add_left _ _)

private theorem map_sum_le_map_of_list_mem {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (map_sum_le_map_of_list_mem c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem flatMap_map_sum_le {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flatMap_map_sum_le g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem map_eq_gt_mul_sum_eq_map {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

def flatMapEqGtTrueFalse (T : Problem) (eq45 : T.V → ℝ) (s : ZeroZero2) : List (Term (NSAbsSomeEq.Pred7 T)) := T.rules.flatMap fun r =>
  NSAbsSomeEq.up T s true (fn184 eq45 r) :: (NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s false f.P, NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T : Problem} {eq45 : T.V → ℝ} {s : ZeroZero2} {m : ℕ}

theorem constraint_isValid (h : NSAbsSomeEq.LeLe T s m) (hl : ∀ r ∈ T.rules, 0 ≤ eq45 r.z ∧ eq45 r.z ≤ T.k) {r : Rule T.ι T.V}
    (hr : r ∈ T.rules) : (Constraint.t r.z r.T (eq45 r.z) : Constraint T.ι T.V).IsValid T.k :=
  ⟨(show (Constraint.t r.z r.T r.θ : Constraint T.ι T.V).IsValid T.k from (h.wf.rule r hr).1).1, hl r hr⟩

theorem mem_flatMap_allAtoms_isValid (h : NSAbsSomeEq.LeLe T s m) (hl : ∀ r ∈ T.rules, 0 ≤ eq45 r.z ∧ eq45 r.z ≤ T.k) :
    (∀ x ∈ flatMapEqGtTrueFalse T eq45 s, x.AllAtoms (NSAbsSomeEq.Pred7.IsValid T m) ∧ numAtoms x ≤ 35 * m ^ 3) ∧
    ((flatMapEqGtTrueFalse T eq45 s).map numAtoms).sum ≤ 35 * m ^ 3 ∧ ∀ r ∈ T.rules, NSAbsSomeEq.up T s true (fn184 eq45 r) ∈ flatMapEqGtTrueFalse T eq45 s ∧
      (NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s false (r.K T.o)) ∈ flatMapEqGtTrueFalse T eq45 s ∧
      ∀ f ∈ r.pl, (NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s false f.P) ∈ flatMapEqGtTrueFalse T eq45 s ∧
        (NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ flatMapEqGtTrueFalse T eq45 s := by
  have hk : T.k ≤ m := h.k
  have h14 : ∀ r ∈ T.rules, (NSAbsSomeEq.up T s true (fn184 eq45 r)).AllAtoms (NSAbsSomeEq.Pred7.IsValid T m) := fun r hr =>
    (ExplicitBounds2.NSNumAtomsFoldr.problemZero2 T s m (wellFormed2 h) r.z r.T _ (constraint_isValid h hl hr)).mono fun _ ha => ha.1
  have h15 : ∀ r ∈ T.rules, (NSAbsSomeEq.up T s false (r.K T.o)).AllAtoms (NSAbsSomeEq.Pred7.IsValid T m) := fun r hr =>
    (ExplicitBounds2.NSNumAtomsFoldr.problemZero3 T s m (wellFormed2 h) _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have h16 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (NSAbsSomeEq.up T s false f.P).AllAtoms (NSAbsSomeEq.Pred7.IsValid T m) := fun r hr f hf =>
    (ExplicitBounds2.NSNumAtomsFoldr.problemZero3 T s m (wellFormed2 h) _ ((ExplicitBounds2.NSNumAtomsFoldr.problemWell2 T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have h17 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (NSAbsSomeEq.up T s true (.atom (.t r.z {f.ϖ} r.θ))).AllAtoms (NSAbsSomeEq.Pred7.IsValid T m) := fun r hr f hf =>
    (ExplicitBounds2.NSNumAtomsFoldr.problemZero2 T s m (wellFormed2 h) r.z {f.ϖ} r.θ ((ExplicitBounds2.NSNumAtomsFoldr.problemWell T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have h6 : ∀ x ∈ flatMapEqGtTrueFalse T eq45 s, x.AllAtoms (NSAbsSomeEq.Pred7.IsValid T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h14 r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h14 r hr, h15 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h14 r hr, h16 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h14 r hr, h17 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have h18 : ∀ (b : Bool) x, numAtoms (NSAbsSomeEq.up T s b x) ≤ c * numAtoms x := fun b x => ExplicitBounds2.NSNumAtomsFoldr.problemZero T s m (wellFormed2 h) b x
  have h8 : ∀ r ∈ T.rules,
      ((NSAbsSomeEq.up T s true (fn184 eq45 r) :: (NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s false f.P, NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          numAtoms).sum ≤ c * (3 * numAtoms (r.K T.o)) := by
    intro r hr
    have hS1 : numAtoms (NSAbsSomeEq.up T s true (fn184 eq45 r)) ≤ c := by simpa [fn184, numAtoms] using h18 true (fn184 eq45 r)
    have hK := h18 false (r.K T.o)
    have h9 : ((r.pl.flatMap fun f =>
        [NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s false f.P, NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          numAtoms).sum ≤ (r.pl.map fun f => c * (numAtoms f.P + 1 + 1 + 1)).sum := by
      refine flatMap_map_sum_le _ _ _ r.pl fun f _ => ?_
      have h1 := h18 false f.P
      have h2 : numAtoms (NSAbsSomeEq.up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [numAtoms] using h18 true (.atom (.t r.z {f.ϖ} r.θ))
      show numAtoms (NSAbsSomeEq.up T s true (fn184 eq45 r)) + numAtoms (NSAbsSomeEq.up T s false f.P) +
        (numAtoms (NSAbsSomeEq.up T s true (fn184 eq45 r)) + numAtoms (NSAbsSomeEq.up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have h10 := (ExplicitBounds2.NSNumAtomsFoldr.problemWell2 T h.wf r hr).1
    have htwo : (r.pl.map fun f => numAtoms f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (numAtoms f.P + 1)).sum :=
      map_sum_le_map_of_list_mem _ _ r.pl fun f _ => by
        have := CoreLib.JetTheory.TransferProp.one_le_numAtoms f.P
        omega
    rw [List.sum_map_mul_left] at h9 htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * numAtoms (r.K T.o) = c + c * (r.pl.map fun f => numAtoms f.P + 1).sum := by rw [h10]; ring
    have e0 : numAtoms (NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s false (r.K T.o)) =
        numAtoms (NSAbsSomeEq.up T s true (fn184 eq45 r)) + numAtoms (NSAbsSomeEq.up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have h19 : ((flatMapEqGtTrueFalse T eq45 s).map numAtoms).sum ≤ 35 * m ^ 3 := by
    have h1 := flatMap_map_sum_le _ numAtoms (fun r => c * (3 * numAtoms (r.K T.o))) T.rules h8
    have h2 : (T.rules.map fun r => c * (3 * numAtoms (r.K T.o))).sum = c * 3 * (T.rules.map fun r => numAtoms (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((flatMapEqGtTrueFalse T eq45 s).map numAtoms).sum ≤ c * 3 * (T.rules.map fun r => numAtoms (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨h6 x hx, (le_sum _ _ (List.mem_map_of_mem hx)).trans h19⟩, h19, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (NSAbsSomeEq.up T s true (fn184 eq45 r) :: (NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s false f.P, NSAbsSomeEq.up T s true (fn184 eq45 r) ⊓ NSAbsSomeEq.up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ flatMapEqGtTrueFalse T eq45 s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

section
variable {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : NSAbsSomeEq.ValLatticePredImp T s m dp w ε)

theorem field_false_le_mul (hH : NSAbsSomeEq.LeLe T s m) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) {r : Rule T.ι T.V} (hr : r ∈ T.rules)
    {f : Factor T.ι T.V} (hf : f ∈ r.pl) (S : L.𝔏) :
    L.field14 r f S (L.ev T false (r.K T.o)) ≤ dp r.z f.ϖ * (f.g * s.N) * (ModularVal.rel S (L.ev T false f.P) +
      ModularVal.rel S (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε := by
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set x2 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, x3⟩ := ExplicitBounds2.NSNumAtomsFoldr.problemWell2 T hH.wf r hr
  obtain ⟨x4, x5⟩ := x3 f hf
  have h14 : numAtoms f.P ≤ T.k := ((ExplicitBounds2.NSNumAtomsFoldr.problemWell T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have x6 := ExplicitBounds2.NSNumAtomsFoldr.problemZero3 T s m (wellFormed2 hH) f.P x4
  have x7 := ExplicitBounds2.NSNumAtomsFoldr.problemZero3 T s m (wellFormed2 hH) (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨x5, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have h10 : numAtoms (NSAbsSomeEq.up T s false f.P) + numAtoms (NSAbsSomeEq.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := ExplicitBounds2.NSNumAtomsFoldr.problemZero T s m (wellFormed2 hH) false f.P
    have h2 := ExplicitBounds2.NSNumAtomsFoldr.problemZero T s m (wellFormed2 hH) false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : numAtoms (Term.atom (Constraint.t T.o {f.ϖ} (f.g + r.θ)) : Term (Constraint T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * numAtoms f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (h14.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * numAtoms f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.s''2 r hr f hf S (P ⊓ O) K
  have e2 := L.le27 r hr f hf (P ⊓ O) K
  have h15 : P ⊓ O ≤ K := (ExplicitBounds2.NSNumAtomsFoldr.false_atom_eval_le T s L.val r).2 f hf
  rw [show ModularVal.rel (P ⊓ O) K = 0 by simp [ModularVal.rel, inf_eq_left.mpr h15], mul_zero] at e2
  have h16 := L.field155 r hr f hf (NSAbsSomeEq.up T s false f.P) (NSAbsSomeEq.up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have x8 := L.s''2 r hr f hf S x2 O
  have x9 := L.le27 r hr f hf S P
  have x10 := L.le27 r hr f hf S x2
  have h17 : L.field14 r f x2 O ≤ 7 * w * ε :=
    (carrierEqValue L).field_evalValue_true_atom (wellFormed2 hH) hε hw r hr f hf
  have h18 : L.io P O ≤ 3 * w * ε := (carrierEqValue L).field_eval_value_eval hε none _ _ x6 x7 h10
  change L.field14 r f S (P ⊓ O) ≤ L.field14 r f S P + L.field14 r f S O + L.io P O at h16
  change L.io P O ≤ 3 * w * ε at h18
  change L.field14 r f S K ≤ c * (ModularVal.rel S P + ModularVal.rel S x2) + 10 * w * ε
  rw [mul_add]
  linarith

theorem map_eq_gt_mul_sum_sub_mul (hH : NSAbsSomeEq.LeLe T s m) (hl : ∀ r ∈ T.rules, 0 ≤ eq45 r.z ∧ eq45 r.z ≤ T.k) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w)
    {r : Rule T.ι T.V} (hr : r ∈ T.rules) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T false f.P) +
        ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum +
        14 * (m : ℝ) * (w : ℝ) * ε / s.N := by
  obtain ⟨-, -, h14, -, -, hlen, -⟩ := ExplicitBounds2.NSNumAtomsFoldr.problemWell T hH.wf T.k le_rfl r hr
  have hN := s.zero_lt20
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.oneLeMul
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have h15 : 1 ≤ m := by exact_mod_cast hm1
  have h16 := hH.k
  have h17 : (NSAbsSomeEq.up T s true (fn184 eq45 r)).AllAtoms (fun a => NSAbsSomeEq.Pred7.IsValid T m a ∧ NSAbsSomeEq.Pred7.AbsSomeEq T (some r.z) a) :=
    ExplicitBounds2.NSNumAtomsFoldr.problemZero2 T s m (wellFormed2 hH) r.z r.T _ (constraint_isValid hH hl hr)
  have h18 : (NSAbsSomeEq.up T s false (r.K T.o)).AllAtoms (fun a => NSAbsSomeEq.Pred7.IsValid T m a ∧ NSAbsSomeEq.Pred7.AbsSomeEq T none a) :=
    ExplicitBounds2.NSNumAtomsFoldr.problemZero3 T s m (wellFormed2 hH) (r.K T.o) (hH.wf.rule r hr).2.1
  have h19 : numAtoms (NSAbsSomeEq.up T s true (fn184 eq45 r)) ≤ 7 * m ^ 2 := by
    have h1 : numAtoms (NSAbsSomeEq.up T s true (fn184 eq45 r)) ≤ 7 * m ^ 2 * numAtoms (fn184 eq45 r) :=
      ExplicitBounds2.NSNumAtomsFoldr.problemZero T s m (wellFormed2 hH) true (fn184 eq45 r)
    simpa [fn184, numAtoms] using h1
  have h20 : numAtoms (NSAbsSomeEq.up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := ExplicitBounds2.NSNumAtomsFoldr.problemZero T s m (wellFormed2 hH) false (r.K T.o)
    have h2 : numAtoms (r.K T.o) ≤ m := h14.trans h16
    calc numAtoms (NSAbsSomeEq.up T s false (r.K T.o)) ≤ 7 * m ^ 2 * numAtoms (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have h22 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right h15 (by norm_num)
  have h10 : numAtoms (NSAbsSomeEq.up T s true (fn184 eq45 r)) + numAtoms (NSAbsSomeEq.up T s false (r.K T.o)) ≤ w := by omega
  have x2 : ((NSAbsSomeEq.up T s true (fn184 eq45 r)).eval L.val ⊔ (NSAbsSomeEq.up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.ZeroZero2.zero3 T.dep s r.ω r.γ) ≤ (NSAbsSomeEq.up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.ZeroZero2.M T.dep s : Term (NSAbsSomeEq.Pred7 T)).eval L.val ⊓ L.val (G.ZeroZero2.zero3 T.dep s r.ω r.γ)) ⊔
        (G.ZeroZero2.Alg T.dep s : Term (NSAbsSomeEq.Pred7 T)).eval L.val ≤ (NSAbsSomeEq.up T s false (r.K T.o)).eval L.val :=
      (ExplicitBounds2.NSNumAtomsFoldr.false_atom_eval_le T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (ExplicitBounds2.NSNumAtomsFoldr.eval_le_dep_term T s L.val true (fn184 eq45 r)) (ExplicitBounds2.NSNumAtomsFoldr.eval_le_dep_term T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have h24 : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.field14 r f (L.ev T true (fn184 eq45 r)) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true (fn184 eq45 r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.memRulesTerm r hr _ _ (h17.mono fun _ h => h.1) (h18.mono fun _ h => h.1) (h17.mono fun _ h => h.2)
      (h18.mono fun _ h => h.2) h10
      (fun β => (ExplicitBounds2.NSNumAtomsFoldr.eval_le_dep_term T s L.val true (fn184 eq45 r)).trans (ExplicitBounds2.NSNumAtomsFoldr.dep_term_pred_eval T s L.val β)) x2
  have hTS : -((3 * (numAtoms (NSAbsSomeEq.up T s true (fn184 eq45 r)) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true (fn184 eq45 r)) :=
    (carrierEqValue L).sub_mul_numAtoms_sub (some r.z) _ h17 ((Nat.le_add_right _ _).trans h10)
  have hTK : -((3 * (numAtoms (NSAbsSomeEq.up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    (carrierEqValue L).sub_mul_numAtoms_sub none _ h18 ((Nat.le_add_left _ _).trans h10)
  have h25 : (numAtoms (NSAbsSomeEq.up T s true (fn184 eq45 r)) : ℝ) + numAtoms (NSAbsSomeEq.up T s false (r.K T.o)) ≤ w := by exact_mod_cast h10
  have h26 : -L.Ψ (some r.z) (L.ev T true (fn184 eq45 r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right h25 hε
    nlinarith
  have h27 : (r.pl.map fun f => L.field14 r f (L.ev T true (fn184 eq45 r)) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T false f.P) +
        ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := map_sum_le_map r.pl (fun f => L.field14 r f (L.ev T true (fn184 eq45 r)) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T false f.P) +
        ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := field_false_le_mul L hH hε hw hr hf (L.ev T true (fn184 eq45 r))
        linarith
    rwa [map_eq_gt_mul_sum_eq_map] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact map_eq_gt_mul_sum_eq_map _ _ _
  rw [hC] at h24
  have h28 : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans h16
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have h29 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right h28 hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have h30 : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, h30]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

theorem aux326 {𝒲 : List (Term (NSAbsSomeEq.Pred7 T))} (hε : 0 ≤ ε) (hw : ∀ x ∈ 𝒲, numAtoms x ≤ w) {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : ModP.ModPSystem p} (ζ : NSAbsFinEq.Struct71 W T.n) (σ : ℝ)
    (E : G.bool T.dep → ModP.Omega → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (h14 : L.MemAbsEval T 𝒲 ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : Term (Constraint T.ι T.V)) (h₁ : NSAbsSomeEq.up T s b u ∈ 𝒲) (h₂ : (NSAbsSomeEq.up T s b u ⊓ NSAbsSomeEq.up T s b' u') ∈ 𝒲) :
    |ModularVal.rel (L.ev T b u) (L.ev T b' u') - ModularVal.rel (G.eqGtDep s ζ E σ y' u) (G.eqGtDep s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have h10 : ∀ x ∈ 𝒲, (numAtoms x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw x hx) hε
  have e₁ := le_trans (h14 _ h₁) (h10 _ h₁)
  have e₂ := le_trans (h14 _ h₂) (h10 _ h₂)
  rw [ExplicitBounds2.NSNumAtomsFoldr.eqGt_eq_eqGt_map T s p W ζ σ E y' hy b u, ExplicitBounds2.NSNumAtomsFoldr.eqGt_eq_eqGt_map T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (ExplicitBounds2.aux357 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm
end

theorem neZero12 {Q : ℕ} {J : ℝ} (hH : NSAbsSomeEq.LeLe T s m) (hl : ∀ r ∈ T.rules, 0 ≤ eq45 r.z ∧ eq45 r.z ≤ T.k)
    (h11 : 0 ≤ J) (hF : NeZeroImp3 T s m Q J (flatMapEqGtTrueFalse T eq45 s)) : NeZeroImpLogPlusLe T eq45 s m Q J := by
  have hT := hH.wf
  intro M hM x2
  obtain ⟨q, hq, x3, x4, x5⟩ := hF M hM x2
  have h14 : 0 < J := ExplicitBounds2.zero_lt10 hq h11 x4
  refine ⟨q, hq, x3, x4, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := x5 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, x6, x7, hU, x8, x9, x10⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, x6, x7, hU, x8, x9, fun y' hy' => ?_⟩
  have h0 := ExplicitBounds2.NSNumAtomsFoldr.zMod_pow_eq_zero T _ J q y e p y' hT hV hy'
  obtain ⟨h6, -, hmem⟩ := mem_flatMap_allAtoms_isValid hH hl
  have key := aux326 L (by positivity) (fun x hx => (h6 x hx).2) ζ σ E y' h0 (x10 y' hy')
  have x11 := ExplicitBounds2.NSNumAtomsFoldr.zero_le_logPlus_div T _ J q y e hT h14 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h8 := map_eq_gt_mul_sum_sub_mul L hH hl (by positivity) (by omega) hr
  obtain ⟨-, -, -, x12, x13, hlen, h9⟩ := ExplicitBounds2.NSNumAtomsFoldr.problemWell T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic2.logPlus (y r.z f.ϖ) / J * f.g ∧ Arithmetic2.logPlus (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h15 := x11 r hr f hf
    have h2' := h9 f hf
    refine ⟨mul_nonneg h15.1 h2'.1, ?_⟩
    have := mul_le_mul h15.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨x14, hC⟩ := ExplicitBounds2.zero_le_map_sum r.pl (fun f => Arithmetic2.logPlus (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨m₁, m₂, m₃⟩ := hmem r hr
  have ht := ExplicitBounds2.map_sum_sub_mul_le_map_eq r.pl (fun f => Arithmetic2.logPlus (y r.z f.ϖ) / J * f.g)
    (fun f => ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T false f.P))
    (fun f => ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ModularVal.rel (G.eqGtDep s ζ E σ y' (fn184 eq45 r)) (G.eqGtDep s ζ E σ y' f.P))
    (fun f => ModularVal.rel (G.eqGtDep s ζ E σ y' (fn184 eq45 r)) (G.eqGtDep s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ModularVal.rel (L.ev T true (fn184 eq45 r)) (L.ev T false (r.K T.o)))
    (ModularVal.rel (G.eqGtDep s ζ E σ y' (fn184 eq45 r)) (G.eqGtDep s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    (key _ _ _ _ m₁ m₂) (fun f hf => ⟨key _ _ _ _ m₁ (m₃ f hf).1, key _ _ _ _ m₁ (m₃ f hf).2⟩) h8
  have he := ExplicitBounds2.NSNumAtomsFoldr.mul_pow_mul_one T.k m _ r.γ s.N hk hH.k hH.oneLeMul x14 hC x12 x13
  rw [sub_zero]
  exact ht.trans (add_le_add le_rfl he)

theorem neZero8 {A : GlobalSystem} {d : DegreeFn A} {S : ExplicitBounds2.FinsetPrimesMem d T.n} {b C Q : ℕ} {J t : ℝ}
    (pre : ExplicitBounds2.ZeroZero2.NumLogLeLe S b C J t (100 * m ^ 3)) (hH : NSAbsSomeEq.LeLe T s m) (hl : ∀ r ∈ T.rules, 0 ≤ eq45 r.z ∧ eq45 r.z ≤ T.k)
    (h11 : 0 ≤ J) (tol : (100 * m ^ 3) ^ 12 ≤ Q) : NeZeroImpLogPlusLe T eq45 s m Q J :=
  have ok := mem_flatMap_allAtoms_isValid hH hl
  neZero12 hH hl h11 (neZero10 pre hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)

end Arithmetic2.Assembly
