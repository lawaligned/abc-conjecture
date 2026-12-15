module

public import Arithmetic.CoreLib.Counting.OneEncodeSub

@[expose] public section

namespace CoreLib.Counting.NSWindowExistsRole
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section

def oneOne2 (a b : F) : SignType := if a = 1 then (if b = 1 then -1 else 1) else 0
def eqEq10 (s : SignType) : Fin 2 → F := ![if s = 0 then 0 else 1, if s = -1 then 1 else 0]

lemma oneOne_eqEq_zero_eqEq (s : SignType) : oneOne2 (eqEq10 s 0) (eqEq10 s 1) = s := by cases s <;> simp [oneOne2, eqEq10]

section Sec120
variable {J optionBoolOption Q N : Type}

structure WindowExistsRole (role : Q × N → J ⊕ optionBoolOption) : Prop where
  window : ∀ j, ∃ p, role p = .inl j
  eq10 : ∀ q t, ∃ n, role (q, n) = .inr t

lemma optionBool_windowExists_role [Fintype J] [Fintype optionBoolOption] [Fintype Q] [Fintype N] [Nonempty optionBoolOption] {n : ℕ}
    (h1 : card J ≤ card Q * n) (h2 : card optionBoolOption + n ≤ card N) : ∃ role : Q × N → J ⊕ optionBoolOption, WindowExistsRole role := by
  obtain ⟨e⟩ : Nonempty (J ↪ Q × Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using h1)
  obtain ⟨f⟩ : Nonempty (optionBoolOption ⊕ Fin n ↪ N) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨t₀⟩ := ‹Nonempty optionBoolOption›
  let eq22 : Q × Fin n → J ⊕ optionBoolOption := Function.extend e .inl fun _ => .inr t₀
  let item (q : Q) : N → J ⊕ optionBoolOption := Function.extend f (Sum.elim .inr fun a => eq22 (q, a)) fun _ => .inr t₀
  refine ⟨fun p => item p.1 p.2, fun j => ⟨((e j).1, f (.inr (e j).2)), ?_⟩, fun q t => ⟨f (.inl t), ?_⟩⟩
  · simp only [item, f.injective.extend_apply, Sum.elim_inr, eq22, Prod.mk.eta, e.injective.extend_apply]
  · simp only [item, f.injective.extend_apply, Sum.elim_inl]

variable {finAbbrevEq Kv : Type} {role : Q × N → J ⊕ (finAbbrevEq → F)}

def elimEqGt14 (role : Q × N → J ⊕ (finAbbrevEq → F)) (tb : (finAbbrevEq → F) → Kv → F) (tag : J → finAbbrevEq → F) (val : J → Kv → F)
    (p : Q × N × (finAbbrevEq ⊕ Kv)) : F :=
  (role (p.1, p.2.1)).elim (fun j => Sum.elim (tag j) (val j) p.2.2) fun t => Sum.elim t (tb t) p.2.2

lemma prod_deduction_eq_gt [Fintype J] [Fintype Q] (h : WindowExistsRole role) (tb : (finAbbrevEq → F) → Kv → F) (tag : J → finAbbrevEq → F)
    (val : J → Kv → F) : ∏ q, Deduction (fun p => elimEqGt14 role tb tag val (q, p)) = ∏ j, indic (val j = tb (tag j)) := by
  simp only [Deduction, prod_indic_eq_indic]
  refine indic_eq_indic ⟨fun H j => ?_, fun H q a b e k => ?_⟩
  · obtain ⟨⟨q, a⟩, ha⟩ := h.window j
    obtain ⟨b, hb⟩ := h.eq10 q (tag j)
    funext k
    simpa [elimEqGt14, ha, hb] using H q a b (fun k => by simp [elimEqGt14, ha, hb]) k
  · have key : ∀ a, elimEqGt14 role tb tag val (q, a, .inr k) = tb (fun k => elimEqGt14 role tb tag val (q, a, .inl k)) k := by
      intro a
      simp only [elimEqGt14]
      cases role (q, a) <;> simp [H]
    rw [key, key, funext e]

lemma unary_eq_gt_elimEq {ι : Type} [Nonempty ι] (tb : (finAbbrevEq → F) → Kv → F) {tag : (ι → F) → J → finAbbrevEq → F}
    {val : (ι → F) → J → Kv → F} (h1 : ∀ j k, Unary (tag · j k)) (h2 : ∀ j k, Unary (val · j k)) (p : Q × N × (finAbbrevEq ⊕ Kv)) :
    Unary fun x => elimEqGt14 role tb (tag x) (val x) p := by
  obtain ⟨q, n, k⟩ := p
  simp only [elimEqGt14]
  cases role (q, n) with
  | inl j => cases k with
    | inl k => exact h1 j k
    | inr k => exact h2 j k
  | inr t => exact Unary.const _
end Sec120

section eq44
variable {J boolCubeAddOneDefEqGt finAbbrevEq : Type} [Fintype J] {i d : ℕ}

abbrev finDefFin (J : Type) (i d : ℕ) := Unit ⊕ J × (fn291 i d ⊕ Fin 2)

def fn253 (u : fn291 i d ⊕ Fin 2 → F) : GroupRing := prodFinAdd (fun a => u (.inl a)) * (oneOne2 (u (.inr 0)) (u (.inr 1)) : GroupRing)

def eq44 (y : (J × boolCubeAddOneDefEqGt) ⊕ finDefFin J i d → F) : GroupRing :=
  indic (y (.inr (.inl ())) = 0) * ∏ j, fn253 fun a => y (.inr (.inr (j, a)))

lemma mul_card [V : Val] (hV : ∀ j ≤ i, V.Struct57 j (oneEncodeSub d)) :
    fn163 (1 + card J * ((i + 1) * 1 + 1)) (eq44 (J := J) (boolCubeAddOneDefEqGt := boolCubeAddOneDefEqGt) (i := i) (d := d)) := by
  have fn94 : ∀ a : (J × boolCubeAddOneDefEqGt) ⊕ finDefFin J i d, Unary fun y : (J × boolCubeAddOneDefEqGt) ⊕ finDefFin J i d → F => y a := Unary.aux45
  refine (fn163.one_one (fn94 (.inr (.inl ()))) (fn94 (.inr (.inl ()))) (fn94 (.inr (.inl ()))) fun a _ _ => a = 0).mul
    (card_mul_eq_gt_prod fun j => fn163.mul ?_ ?_)
  · exact aux523 (card_mul_eq_gt_prod fun l : Fin (i + 1) => fn163.eq10 (hV l (Nat.lt_succ_iff.1 l.2))
      fun t => fn94 (.inr (.inr (j, .inl (l, t))))) (by simp)
  · exact fn163.val (fn94 (.inr (.inr (j, .inr 0)))) (fn94 (.inr (.inr (j, .inr 1)))) (fn94 (.inr (.inl ())))
      fun a b _ => (oneOne2 a b : GroupRing)

lemma nrm_le_pow_add {D : ℕ} (hD : 2 ^ d ≤ D) (u : fn291 i d ⊕ Fin 2 → F) : nrm D (fn253 u) ≤ 2 ^ (i + 1) :=
  calc _ ≤ _ := nrm_mul_le_nrm
    _ ≤ (2 : ℝ) ^ (i + 1) * 1 := mul_le_mul (nrm_prodFin_le_pow hD _) (ExistsSignTypeEq.coe _).nrm_le2 (zero_le_nrm _ _) (by positivity)
    _ = _ := mul_one _

lemma nrm_le_pow_card {D : ℕ} (hD : 2 ^ d ≤ D) (y : (J × boolCubeAddOneDefEqGt) ⊕ finDefFin J i d → F) :
    nrm D (eq44 y) ≤ 2 ^ (card J * (i + 1)) :=
  calc _ ≤ _ := nrm_mul_le_nrm
    _ ≤ 1 * ∏ _j : J, (2 : ℝ) ^ (i + 1) := mul_le_mul (nrm_indic_le_one _) ((nrm_prod_mem_le _ _).trans
        (prod_le_prod₀ (fun _ _ => zero_le_nrm _ _) fun _ _ => nrm_le_pow_add hD _)) (zero_le_nrm _ _) zero_le_one
    _ = _ := by rw [one_mul, prod_const, card_univ, ← pow_mul, mul_comm]

lemma supportedBetween_zero_add_one2 (y : (J × boolCubeAddOneDefEqGt) ⊕ finDefFin J i d → F) : SupportedBetween 0 (i + 1) (eq44 y) :=
  (ExistsSignTypeEq.indic _).f670928.mul (SupportedBetween.aux5 fun _ _ => (supportedBetween_zero_add_one _).mul (ExistsSignTypeEq.coe _).f670928)

def eqGt14 (e : boolCubeAddOneDefEqGt ⊕ fn291 i d ↪ finAbbrevEq) (y : (J × boolCubeAddOneDefEqGt) ⊕ finDefFin J i d → F) (j : J) : finAbbrevEq → F :=
  Function.extend e (Sum.elim (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) 0

def fn214 (e : boolCubeAddOneDefEqGt ⊕ fn291 i d ↪ finAbbrevEq) (β : (boolCubeAddOneDefEqGt → F) → (fn291 i d → F) → SignType) (t : finAbbrevEq → F) : Fin 2 → F :=
  eqEq10 (β (fun k => t (e (.inl k))) fun a => t (e (.inr a)))

omit [Fintype J] in
lemma unary_eqGt (e : boolCubeAddOneDefEqGt ⊕ fn291 i d ↪ finAbbrevEq) (j : J) (k : finAbbrevEq) : Unary (eqGt14 e · j k) := by
  by_cases h : ∃ a, e a = k
  · obtain ⟨a, rfl⟩ := h
    simp only [eqGt14, e.injective.extend_apply]
    cases a <;> exact Unary.aux45 _
  · simp only [eqGt14, Function.extend_apply' _ _ _ h]
    exact Unary.const _

omit [Fintype J] in
lemma eqGt_eq_eqEq_eq_gt_inl_eq (e : boolCubeAddOneDefEqGt ⊕ fn291 i d ↪ finAbbrevEq) (β : (boolCubeAddOneDefEqGt → F) → (fn291 i d → F) → SignType)
    (y : (J × boolCubeAddOneDefEqGt) ⊕ finDefFin J i d → F) (j : J) :
    fn214 e β (eqGt14 e y j) = eqEq10 (β (fun k => y (.inl (j, k))) fun a => y (.inr (.inr (j, .inl a)))) := by
  simp only [fn214, eqGt14, e.injective.extend_apply, Sum.elim_inl, Sum.elim_inr]

lemma mul_indic_eq_gt (β : (fn291 i d → F) → SignType) :
    ∑ u : fn291 i d ⊕ Fin 2 → F, fn253 u * indic ((fun k => u (.inr k)) = eqEq10 (β fun a => u (.inl a))) =
      ∑ φ, prodFinAdd φ * (β φ : GroupRing) := by
  rw [sum_eq_eq]
  refine sum_congr rfl fun φ _ => ?_
  simp only [fn253, Sum.elim_inl, Sum.elim_inr, mul_comm _ (indic _)]
  rw [sum_indic_eq_mul_eq2 (eqEq10 (β φ)) fun v => prodFinAdd φ * (oneOne2 (v 0) (v 1) : GroupRing), oneOne_eqEq_zero_eqEq]

variable {Q N : Type} [Fintype Q] {role : Q × N → J ⊕ (finAbbrevEq → F)}

def elimEqEqGtEq (role : Q × N → J ⊕ (finAbbrevEq → F)) (e : boolCubeAddOneDefEqGt ⊕ fn291 i d ↪ finAbbrevEq) (β : (boolCubeAddOneDefEqGt → F) → (fn291 i d → F) → SignType)
    (y : (J × boolCubeAddOneDefEqGt) ⊕ finDefFin J i d → F) : Q × N × (finAbbrevEq ⊕ Fin 2) → F :=
  elimEqGt14 role (fn214 e β) (eqGt14 e y) fun j k => y (.inr (.inr (j, .inr k)))

lemma elim_mul_prod_deduction (h : WindowExistsRole role) (e : boolCubeAddOneDefEqGt ⊕ fn291 i d ↪ finAbbrevEq) (β : (boolCubeAddOneDefEqGt → F) → (fn291 i d → F) → SignType) (x : J × boolCubeAddOneDefEqGt → F) :
    ∑ u : finDefFin J i d → F, eq44 (Sum.elim x u) * ∏ q, Deduction (fun p => elimEqEqGtEq role e β (Sum.elim x u) (q, p)) =
      ∏ j, ∑ φ, prodFinAdd φ * (β (fun k => x (j, k)) φ : GroupRing) := by
  simp only [elimEqEqGtEq, prod_deduction_eq_gt h, eqGt_eq_eqEq_eq_gt_inl_eq, eq44, Sum.elim_inl, Sum.elim_inr, mul_assoc, ← prod_mul_distrib,
    ← mul_indic_eq_gt]
  rw [sum_eq_eq, ← sum_prod_eq_prod, ← eq_gt_eq_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, ← mul_sum, ← sum_mul]
  rw [sum_indic_eq_indic2 (Q := fun a : Unit → F => a () = 0) (p := True) (fun _ _ => trivial)
    fun _ => ⟨0, rfl, fun a ha => funext fun _ => ha⟩, indic_true_eq_one, one_mul]
end eq44

lemma nrm_prod_le_pow_mul_pow {T D n : ℕ} {f : BoolCube T → GroupRing} (h : ∀ g, nrm D (f g) ≤ 2 ^ n) : nrm D (∏ g, f g) ≤ 2 ^ (n * 2 ^ T) :=
  calc _ ≤ _ := nrm_prod_mem_le _ _
    _ ≤ ∏ _g : BoolCube T, (2 : ℝ) ^ n := prod_le_prod₀ (fun _ _ => zero_le_nrm _ _) fun g _ => h g
    _ = _ := by simp [← pow_mul]

lemma le_mul_pow_mul_and {k n W : ℕ} (hk : 3 ≤ k) (h : 2 * n ≤ W * 2 ^ (2 * k)) :
    n ≤ W * 2 ^ (2 * k - 1) ∧ 2 ^ (k - 2) + 2 ^ (2 * k - 1) ≤ 2 ^ (2 * k) := by
  have e : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by rw [← pow_succ']; congr 1; omega
  have l : 2 ^ (k - 2) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right two_pos (by omega)
  rw [e, mul_left_comm] at h
  omega

theorem pre [V : Val] {Struct60 : Frame} {T i c h D₁ m d k W : ℕ} {J boolCubeAddOneDefEqGt : Type} [Fintype J] [Fintype boolCubeAddOneDefEqGt]
    {E : (boolCubeAddOneDefEqGt → F) → GroupRing} (hE : ∀ x, nrm D₁ (E x) ≤ 2 ^ m ∧ SupportedBetween 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ Struct60.D) (hV : ∀ j ≤ i, V.Struct57 j (oneEncodeSub d)) (h3 : card boolCubeAddOneDefEqGt + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k)) (hF : Struct60.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + Struct60.s ≤ h) :
    fn153 Struct60 i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (prodEqGtStructureImpSrc (T := T) (J := J) E)
      (prodDeductionEq (Q := Fin W) (J := Fin (2 ^ (2 * k))) (finAbbrevEq := Fin (k - 2)) (Kv := Fin 2)) := by
  choose β hβ using fun x => signType_impAdd_sum_prodFin h0 (hE x).1 (hE x).2 h1
  obtain ⟨e⟩ : Nonempty (boolCubeAddOneDefEqGt ⊕ fn291 i d ↪ Fin (k - 2)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨r1, r2⟩ := le_mul_pow_mul_and (k := k) (by omega) h4
  obtain ⟨role, hr⟩ := optionBool_windowExists_role (J := J) (optionBoolOption := Fin (k - 2) → F) (Q := Fin W) (N := Fin (2 ^ (2 * k)))
    (n := 2 ^ (2 * k - 1)) (by simpa using r1) (by simpa using r2)
  have hik : i + 2 ≤ k := by nlinarith [Nat.zero_le (i * d), Nat.zero_le (card boolCubeAddOneDefEqGt)]
  have hA : card (finDefFin J i d) ≤ card J * k + 1 := by
    have : card J * ((i + 1) * (d + 1) + 2) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    omega
  have hn : ∀ x : BoolCube T → (J × boolCubeAddOneDefEqGt) ⊕ finDefFin J i d → F, nrm Struct60.D (∏ g, eq44 (x g)) ≤ 2 ^ (card J * k * 2 ^ T) :=
    fun x => nrm_prod_le_pow_mul_pow fun g => (nrm_le_pow_card h2 _).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))
  have he : ∀ x : BoolCube T → (J × boolCubeAddOneDefEqGt) ⊕ finDefFin J i d → F, SupportedBetween 0 (i + 1) (∏ g, eq44 (x g)) :=
    fun x => SupportedBetween.aux5 fun g _ => supportedBetween_zero_add_one2 _
  have hs : ∀ x : BoolCube T → Fin W × Fin (2 ^ (2 * k)) × (Fin (k - 2) ⊕ Fin 2) → F, ExistsSignTypeEq (prodDeductionEq x) :=
    fun x => ExistsSignTypeEq.aux5 fun g => ExistsSignTypeEq.aux5 fun q => ExistsSignTypeEq.indic _
  refine ⟨finDefFin J i d, inferInstance, fun x => ∏ g, eq44 (x g), elimEqEqGtEq role e β, hA, ?_, fun x => ⟨hn x, he x⟩,
    unary_eq_gt_elimEq _ (unary_eqGt e) fun j t => Unary.aux45 _, fun h' => ?_⟩
  · refine (ExistsFintypeBoolCube.loc2 (mul_card hV)).mono ?_ le_rfl fun _ _ => rfl
    have : card J * ((i + 1) * 1 + 1) ≤ card J * k := Nat.mul_le_mul_left _ (by omega)
    show _ ≤ 10 * (card J * k + 1)
    omega
  refine FintypeImpGroupRing.fintypeImp_struct_one (m := 2 * (card J * k + 1) * 2 ^ T) hF (fun z _ _ => ?_)
    (fun z _ _ => SupportedBetween.aux16 fun u _ => (he _).mul (hs _).f670928) (fun z _ _ => ?_) hc
  · simp only [prodDeductionEq, ← prod_mul_distrib]
    rw [sum_prod_eq_prod fun g u => eq44 (Sum.elim (z g) u) * ∏ q, Deduction fun p => elimEqEqGtEq role e β (Sum.elim (z g) u) (q, p)]
    simp only [elim_mul_prod_deduction hr]
    exact ImpAddSingle.aux5 fun g _ => ImpAddSingle.aux5 fun j _ => hβ _
  · have hu : (card (BoolCube T → finDefFin J i d → F) : ℝ) ≤ 2 ^ ((card J * k + 1) * 2 ^ T) := by
      have : card (BoolCube T → finDefFin J i d → F) = 2 ^ (card (finDefFin J i d) * 2 ^ T) := by
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
      rw [this]
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ hA)
    calc _ ≤ _ := nrm_sum_mem_le _ _
      _ ≤ ∑ _u : BoolCube T → finDefFin J i d → F, (2 : ℝ) ^ (card J * k * 2 ^ T) * 1 := sum_le_sum fun u _ =>
          nrm_mul_le_nrm.trans (mul_le_mul (hn _) (hs _).nrm_le2 (zero_le_nrm _ _) (by positivity))
      _ ≤ 2 ^ ((card J * k + 1) * 2 ^ T) * 2 ^ (card J * k * 2 ^ T) := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
          gcongr
      _ ≤ _ := by
          rw [← pow_add, ← add_mul]
          exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))

end
end CoreLib.Counting.NSWindowExistsRole
