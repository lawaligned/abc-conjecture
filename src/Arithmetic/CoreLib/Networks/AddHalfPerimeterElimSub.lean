module

public import Arithmetic.CoreLib.Networks.PiProdEqSum
public import Arithmetic.CoreLib.Networks.DefSumAddHalfPerimeterInsert
import Arithmetic.CoreLib.Networks.PowerOfMemOneEqMemOne

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NS2
open Network NSAbsEqOmit
open Flat (halfPerimeter)

theorem eqGt_tov412880_sSup_add {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat)
    {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I] [MulAction.IsPretransitive Γ I]
    (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ} (hw : ∀ v g x, wt v (ρ v g x) = wt v x)
    (S : Finset V) (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → Plane) (q : V) :
    (eqGtG_nonneg F.toImpZeroImp y).sSupAbsExistsImpZero T wt + ((halfPerimeter fun v : (insert q S : Finset V) => y v) - halfPerimeter fun v : S => y v) *
      Real.log (Fintype.card I) ≤ (eqGtG_nonneg F.toImpZeroImp y).sSupAbsExistsImpZero (memOneEq2 {u} q c T) fun v a => wt v a.1 := by
  have x2 {Y : V → Type} {J : Type} (R : (∀ v, Y v) → ℚ) (d : ∀ v, Y v → J) :
      ∀ x, R x ≠ 0 → ∀ v ∈ ({u} : Finset V), ∀ v' ∈ ({u} : Finset V), d v (x v) = d v' (x v') := by
    intro x _ v fn94 v' hv'
    rw [mem_singleton.1 fn94, mem_singleton.1 hv']
  rw [← le_sub_iff_add_le]
  refine ImpFintypeImp.sSup_le2 _ h0 _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a, wt v a * τ v a
  have hres : ExistsImpEq (eq7 (fun _ a => a) T n τ) (zero3 T wt n b) := by
    refine existsImp4 (fun v a => AbsEqOmit a (τ v)) (fun _ a => a) (fun z hz => ?_) fun z hz => (absEq_and_eq_gt hz).1
    rw [eq_gt_eq_absEq, ite_eq_left hz, zero3, ite_eq_left fun v => (hz v).sum_eq_sum4 (wt v)]
  have x3 := hres.ne_zero14 hτ
  have : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) := ⟨fun ω ω' =>
    ⟨fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose,
      funext fun i => (MulAction.exists_smul_eq Γ (ω i) (ω' i)).choose_spec⟩⟩
  let ρ' (v : V) : (Fin n → Γ) →* Equiv.Perm (Fin n → X v) :=
    MonoidHom.mk' (fun g => Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext x i; simp
  let c' (v : V) (a : Fin n → X v) (i : Fin n) : I := c v (a i)
  have h1 := defSum_add_halfPerimeter_insert F ρ' (zero3 T wt n b) x3 (fun g x => by simp [zero3, powerOf, ρ', hT, hw]) S
    (fun v fn94 x a => ?_) hu c' (fun g x => funext fun i => hc (g i) (x i)) y q
  · have h2 := (eqGtG_nonneg F.toImpZeroImp y).add_le_mul_sSup ((existsImp_memOne (singleton_nonempty u) (x2 T c) q).ne_zero14 h0)
      (fun v a => wt v a.1)
      ((existsImp_memOne (c := c') (singleton_nonempty u) (x2 _ c') q).ne_zero14 x3)
      (fun v a => ∑ i, wt v (a.1 i) = b v) (fun _ a i => (a.1 i, a.2 i))
      (fun z hz => by
        rw [powerOf_memOne_eq_memOne]
        simp only [memOneEq2, zero3, hz, implies_true, ite_true, c'])
      (fun z hz => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1) (w := ∑ v, b v)
      fun z hz => (sum_congr rfl fun v _ => (ite_ne_right_iff.1 (ite_ne_right_iff.1 hz).2).1 v).ge
    have h3 := F.eq52 hres y
    have h4 : sumMulNamespace wt τ = ∑ v, b v := rfl
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
    simp only [eqGt_eq_defSum] at h2 ⊢
    linarith
  · have hwt (v' : V) : ∑ i, wt v' (Function.update x v a v' i) = ∑ i, wt v' (x v' i) := by
      by_cases h : v' = v
      · subst h
        simp only [hS' v' fn94]
      · rw [Function.update_of_ne h]
    have x4 (i : Fin n) : T (fun v' => Function.update x v a v' i) = T fun v' => x v' i := by
      rw [← hS v fn94 (fun v' => x v' i) (a i)]
      exact congrArg T (funext fun v' => Function.apply_update (fun v' (w : Fin n → X v') => w i) x v a v')
    simp only [zero3, powerOf, hwt, x4]

variable (F : Flat) (a : Network) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V) (c : a.X v₀ → M)
  (q : Q → Plane)

open Classical in
def memInrEq (D : Finset Q) (z : ∀ v, (a.eq60 v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def disjSumTheoremEq (S : Finset a.V) (D : Finset Q) : Finset (a.eq60 v₀ c q).V := S.disjSum D

theorem eq395 (z : ∀ v, (a.eq60 v₀ c q).X v) : (a.eq60 v₀ c q).fn149 z = a.fn149 fun v => z (.inl v) := by
  have : (a.eq60 v₀ c q).fn149 z = ∑ v : a.V ⊕ Q, (a.eq60 v₀ c q).wt v (z v) + a.field7 := rfl
  rw [this, Fintype.sum_sum_type]
  exact congrArg (· + a.field7) ((congrArg _ sum_const_zero).trans (add_zero _))

theorem memInr_univ_eq : memInrEq a v₀ c q univ = (a.eq60 v₀ c q).T := by
  classical
  funext z
  exact if_congr ⟨fun h p => h p (mem_univ p), fun h p _ => h p⟩ rfl rfl

open Classical in
theorem memInr_insert_eq_inr (D : Finset Q) (p : Q) (z : ∀ v, (a.eq60 v₀ c q).X v) : memInrEq a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then memInrEq a v₀ c q D z else 0 :=
  (if_congr (forall_mem_insert ..) rfl rfl).trans (ite_and ..)

theorem disjSum_insert_eq_insert (S : Finset a.V) (D : Finset Q) (p : Q) :
    disjSumTheoremEq a v₀ c q S (insert p D) = insert (.inr p) (disjSumTheoremEq a v₀ c q S D) := by
  ext (v | v)
  · exact inl_mem_disjSum.trans ⟨fun h => mem_insert_of_mem (inl_mem_disjSum.2 h),
      fun h => (mem_insert.1 h).elim (fun h => nomatch h) inl_mem_disjSum.1⟩
  · exact inr_mem_disjSum.trans (mem_insert.trans <| Iff.symm <| mem_insert.trans <|
      or_congr Sum.inr_injective.eq_iff inr_mem_disjSum)

theorem halfPerimeter_disjSum_empty_eq (S : Finset a.V) :
    (halfPerimeter fun v : disjSumTheoremEq a v₀ c q S ∅ => (a.eq60 v₀ c q).y v) = halfPerimeter fun v : S => a.y v := by
  refine halfPerimeter_eq_halfPerimeter _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, fn94⟩, rfl⟩
    · exact ⟨⟨v, inl_mem_disjSum.1 fn94⟩, rfl⟩
    · exact absurd (inr_mem_disjSum.1 fn94) (notMem_empty v)
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩

theorem halfPerimeter_disjSum_univ_eq (S : Finset a.V) :
    (halfPerimeter fun v : disjSumTheoremEq a v₀ c q S univ => (a.eq60 v₀ c q).y v) = halfPerimeter (Sum.elim (fun v : S => a.y v) q) := by
  refine halfPerimeter_eq_halfPerimeter _ _ (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨⟨v | v, fn94⟩, rfl⟩
    · exact ⟨.inl ⟨v, inl_mem_disjSum.1 fn94⟩, rfl⟩
    · exact ⟨.inr v, rfl⟩
  · rintro _ ⟨v | v, rfl⟩
    · exact ⟨⟨.inl v, inl_mem_disjSum.2 v.2⟩, rfl⟩
    · exact ⟨⟨.inr v, inr_mem_disjSum.2 (mem_univ v)⟩, rfl⟩

theorem pred_eqDef_memInr (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.Pred28 ((a.eq60 v₀ c q).eqDefEqField (memInrEq a v₀ c q D)) := by
  classical
  refine Pred28.pred8 ⟨a.V ⊕ Q, Sum.elim a.y q, .inl, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x x' => x' (.inl v) = x v) fun p _ x' => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp, ?_⟩
    (fun x x' hx' hA => ?_) (fun x x₁ x₂ h₁ h₂ hA₁ hA₂ => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg (fun m : M => ∀ hp : p ∉ D, m = m₀ p hp) (h' _ rfl)
  · obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(ite_eq_left (ite_ne_right_iff.1 hx').1).symm, (eq395 a v₀ c q x').ge⟩
  · funext o
    rcases o with v | p
    · exact (hA₁ (.inl v)).trans (hA₂ (.inl v)).symm
    · by_cases hp : p ∈ D
      · exact ((ite_ne_right_iff.1 h₁).1 p hp).trans <| Eq.trans
          (congrArg c ((hA₁ (.inl v₀)).trans (hA₂ (.inl v₀)).symm)) ((ite_ne_right_iff.1 h₂).1 p hp).symm
      · exact (hA₁ (.inr p) hp).trans (hA₂ (.inr p) hp).symm
  · refine ⟨Sum.rec x fun p => if hp : p ∈ D then c (x v₀) else m₀ p hp,
      ite_ne_right_iff.2 ⟨fun p hp => dite_eq_left hp, hx⟩, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact fun hp => dite_eq_right hp

theorem memInr_ne_zero (h0 : a.T ≠ 0) (D : Finset Q) : memInrEq a v₀ c q D ≠ 0 :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  Pred28.ne_zero14 (pred_eqDef_memInr a v₀ c q D fun _ _ => c (x v₀)) h0

theorem pred77 : a.Pred28 (a.eq60 v₀ c q) := by
  have := pred_eqDef_memInr a v₀ c q univ fun p hp => absurd (mem_univ p) hp
  rwa [memInr_univ_eq] at this

theorem eqDef_memInr_empty_pred : ((a.eq60 v₀ c q).eqDefEqField (memInrEq a v₀ c q ∅)).Pred28 a :=
  Pred28.aux207 (a := (a.eq60 v₀ c q).eqDefEqField (memInrEq a v₀ c q ∅)) Sum.inl (fun _ => rfl) (fun _ _ => True)
    (fun _ x => x) (fun _ _ => ite_eq_left (by simp)) (fun _ _ _ => trivial) fun z _ => (eq395 a v₀ c q z).le

def memInrTheoremNe (D : Finset Q) : ℝ := ((a.eq60 v₀ c q).eqDefEqField (memInrEq a v₀ c q D)).fn243 F

theorem memInr_empty_eq (h0 : a.T ≠ 0) : memInrTheoremNe F a v₀ c q ∅ = a.fn243 F :=
  let ⟨x, _⟩ := Function.ne_iff.1 h0
  le_antisymm (Pred28.le276 F (eqDef_memInr_empty_pred a v₀ c q) (memInr_ne_zero a v₀ c q h0 ∅))
    (Pred28.le276 F (pred_eqDef_memInr a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem memInr_univ_eq2 : memInrTheoremNe F a v₀ c q univ = (a.eq60 v₀ c q).fn243 F := by
  rw [memInrTheoremNe, memInr_univ_eq]
  rfl

variable (c : ∀ v, a.X v → M)

def eq11 : ∀ v, (a.eq60 v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem memInr_insert_le_memInr (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) : memInrTheoremNe F a v₀ (c v₀) q (insert p D) ≤ memInrTheoremNe F a v₀ (c v₀) q D +
      ((halfPerimeter fun v : disjSumTheoremEq a v₀ (c v₀) q S (insert p D) => (a.eq60 v₀ (c v₀) q).y v) -
        halfPerimeter fun v : disjSumTheoremEq a v₀ (c v₀) q S D => (a.eq60 v₀ (c v₀) q).y v) * Real.log (Fintype.card M) := by
  classical
  have hv₀ : Sum.inl v₀ ∈ disjSumTheoremEq a v₀ (c v₀) q S D := inl_mem_disjSum.2 h₀
  have x2 (z) (hz : memInrEq a v₀ (c v₀) q D z ≠ 0) :
      ∀ u ∈ disjSumTheoremEq a v₀ (c v₀) q S D, eq11 a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro (u | u) hu
    · exact hc _ (ite_ne_right_iff.1 hz).2 u (inl_mem_disjSum.1 hu) v₀ h₀
    · exact (ite_ne_right_iff.1 hz).1 u (inr_mem_disjSum.1 hu)
  have h1 := eqGt_sSup_memOne_eq_gt_one_le F.toImpZeroImp (memInr_ne_zero a v₀ (c v₀) q h0 D) (a.eq60 v₀ (c v₀) q).y (a.eq60 v₀ (c v₀) q).wt
    _ ⟨_, hv₀⟩ (eq11 a v₀ q c) (fun z hz u hu v fn94 => (x2 z hz u hu).trans (x2 z hz v fn94).symm) (.inr p)
  have h2 := (eqGtG_nonneg F.toImpZeroImp (a.eq60 v₀ (c v₀) q).y).sSup_le_sSup7
    (T := memOneEq2 (disjSumTheoremEq a v₀ (c v₀) q S D) (.inr p) (eq11 a v₀ q c) (memInrEq a v₀ (c v₀) q D))
    (fun v x => (x, eq11 a v₀ q c v x)) (fun z => ?_) (memInr_ne_zero a v₀ (c v₀) q h0 (insert p D))
    (ws := (a.eq60 v₀ (c v₀) q).wt) (wt := fun v x => (a.eq60 v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  · rw [eq_halfPerimeter, eq_halfPerimeter, ← disjSum_insert_eq_insert] at h1
    exact (add_le_add_left (h2.trans h1) a.field7).trans_eq (add_right_comm ..)
  · rw [memInr_insert_eq_inr]
    by_cases hz : memInrEq a v₀ (c v₀) q D z = 0
    · simp only [memOneEq2, hz, ite_self]
    · exact if_congr ⟨fun h u hu => (x2 z hz u hu).trans h.symm, fun h => (h _ hv₀).symm⟩ rfl rfl

theorem le_add_halfPerimeter_elim (h0 : a.T ≠ 0) (S : Finset a.V) (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.eq60 v₀ (c v₀) q).fn243 F ≤ a.fn243 F +
      (halfPerimeter (Sum.elim (fun v : S => a.y v) q) - halfPerimeter fun v : S => a.y v) * Real.log (Fintype.card M) := by
  have key (D : Finset Q) : memInrTheoremNe F a v₀ (c v₀) q D ≤ a.fn243 F +
      ((halfPerimeter fun v : disjSumTheoremEq a v₀ (c v₀) q S D => (a.eq60 v₀ (c v₀) q).y v) - halfPerimeter fun v : S => a.y v) *
        Real.log (Fintype.card M) := by
    induction D using Finset.induction_on with
    | empty => rw [memInr_empty_eq F a v₀ _ q h0, halfPerimeter_disjSum_empty_eq, sub_self, zero_mul, add_zero]
    | insert p D _ ih => linarith [memInr_insert_le_memInr F a v₀ q c h0 S hc h₀ D p]
  simpa only [memInr_univ_eq2, halfPerimeter_disjSum_univ_eq] using key univ

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M] (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x) (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem memInr_add_halfPerimeter_disjSum (D : Finset Q) {p : Q} (hp : p ∉ D) : memInrTheoremNe F a v₀ (c v₀) q D +
    ((halfPerimeter fun v : disjSumTheoremEq a v₀ (c v₀) q univ (insert p D) => (a.eq60 v₀ (c v₀) q).y v) -
      halfPerimeter fun v : disjSumTheoremEq a v₀ (c v₀) q univ D => (a.eq60 v₀ (c v₀) q).y v) * Real.log (Fintype.card M) ≤
    memInrTheoremNe F a v₀ (c v₀) q (insert p D) := by
  classical
  have hoff : ∀ v ∉ disjSumTheoremEq a v₀ (c v₀) q univ D, ∃ p' ∉ D, v = .inr p' := by
    rintro (v | v) fn94
    · exact absurd (inl_mem_disjSum.2 (mem_univ v)) fn94
    · exact ⟨v, fun h => fn94 (inr_mem_disjSum.2 h), rfl⟩
  have hD := memInr_ne_zero a v₀ (c v₀) q h0 D
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.eq60 v₀ (c v₀) q).X v) := Sum.rec ρ fun _ => MulAction.toPermHom Γ M
  have h1 := eqGt_tov412880_sSup_add F ρ' hD (fun g z => ?_) (wt := (a.eq60 v₀ (c v₀) q).wt)
    (Sum.rec hw fun _ _ _ => rfl) (disjSumTheoremEq a v₀ (c v₀) q univ D) (fun v fn94 z m => ?_) (fun v fn94 m => ?_)
    (inl_mem_disjSum.2 (mem_univ v₀)) (eq11 a v₀ q c) hc (a.eq60 v₀ (c v₀) q).y (.inr p)
  · have h2 := (eqGtG_nonneg F.toImpZeroImp (a.eq60 v₀ (c v₀) q).y).sSup_le_sSup7 (X := fun v => (a.eq60 v₀ (c v₀) q).X v × M)
      (S := memOneEq2 {.inl v₀} (.inr p) (eq11 a v₀ q c) (memInrEq a v₀ (c v₀) q D))
      (T := memInrEq a v₀ (c v₀) q (insert p D))
      (Sum.rec (fun _ x => x.1) fun p' x => if p' = p then x.2 else x.1) (fun z => ?_)
      ((existsImp_memOne (singleton_nonempty _) (fun x _ v fn94 v' hv' => by
        rw [mem_singleton.1 fn94, mem_singleton.1 hv']) _).ne_zero14 hD)
      (ws := fun v x => (a.eq60 v₀ (c v₀) q).wt v x.1) (wt := (a.eq60 v₀ (c v₀) q).wt)
      (Sum.rec (fun _ _ => le_rfl) fun _ _ => le_rfl)
    · rw [← disjSum_insert_eq_insert] at h1
      exact (add_right_comm ..).trans_le (add_le_add_left (h1.trans h2) a.field7)
    · rw [memInr_insert_eq_inr]
      refine if_congr ?_ (if_congr (forall₂_congr fun p' hp' => Eq.congr_left ?_) rfl rfl) rfl
      · exact (forall_congr' fun u => imp_congr_left mem_singleton).trans <| forall_eq.trans <|
          eq_comm.trans (Eq.congr_left (ite_eq_left rfl).symm)
      · exact (ite_eq_right (ne_of_mem_of_not_mem hp' hp)).symm
  · refine if_congr (forall₂_congr fun p' _ => ?_) (hT g _) rfl
    exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
  · obtain ⟨p', hp', rfl⟩ := hoff v fn94
    refine if_congr (forall₂_congr fun p'' hp'' => Eq.congr ?_ ?_) (congrArg a.T (funext fun v => ?_)) rfl
    · exact Function.update_of_ne (Sum.inr_injective.ne (ne_of_mem_of_not_mem hp'' hp')) ..
    · exact congrArg _ (Function.update_of_ne Sum.inl_ne_inr ..)
    · exact Function.update_of_ne Sum.inl_ne_inr ..
  · obtain ⟨p', -, rfl⟩ := hoff v fn94
    rfl

theorem add_halfPerimeter_elim_sub : a.fn243 F + (halfPerimeter (Sum.elim a.y q) - halfPerimeter a.y) * Real.log (Fintype.card M) ≤
    (a.eq60 v₀ (c v₀) q).fn243 F := by
  have e₀ : (halfPerimeter fun v : (univ : Finset a.V) => a.y v) = halfPerimeter a.y :=
    halfPerimeter_eq_halfPerimeter _ _ (by ext; simp)
  have e₁ : halfPerimeter (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) = halfPerimeter (Sum.elim a.y q) :=
    halfPerimeter_eq_halfPerimeter _ _ (by ext; simp)
  have key (D : Finset Q) : a.fn243 F +
      ((halfPerimeter fun v : disjSumTheoremEq a v₀ (c v₀) q univ D => (a.eq60 v₀ (c v₀) q).y v) - halfPerimeter a.y) *
        Real.log (Fintype.card M) ≤ memInrTheoremNe F a v₀ (c v₀) q D := by
    induction D using Finset.induction_on with
    | empty => rw [memInr_empty_eq F a v₀ _ q h0, halfPerimeter_disjSum_empty_eq, e₀, sub_self, zero_mul, add_zero]
    | insert p D hp ih => linarith [memInr_add_halfPerimeter_disjSum F a v₀ q c ρ h0 hT hw hc D hp]
  simpa only [memInr_univ_eq2, halfPerimeter_disjSum_univ_eq, e₁] using key univ
end

end CoreLib.Networks.NS2
