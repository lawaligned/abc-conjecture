module

public import Arithmetic.CoreLib.Counting.ElimSomeEq

@[expose] public section

namespace CoreLib.Counting.NSAux
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace NSDef4

section existsFintype_pow
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : Struct51 (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : FintypeZeroPredImpGroupRing}

lemma algPow_mul_add_mul_add_eq_gt {ν : (R → F) → N} (h : AlgPowAdd Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : Struct50 z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : AlgPowAdd Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) :=
  (h.sum' (fun j => some (r j)) f (hι.mono (Nat.le_add_right _ L)) le_rfl
    (fun n b => (sum_le_card_nsmul _ _ _ fun j _ => hf j n _).trans (mul_le_pow_add5 hι (le_pow26 L)))
    (pow_le_pow11 (c := 0) zero_le)).mono ((mul_le_pow_add5 (le_pow26 2) le_rfl).trans (pow_le_pow11 (by omega))) le_rfl

lemma struct_card_add_uniformBounds : Struct50 z (card H + 4) (UniformBounds z H) :=
  (Struct50.aux5 (Struct50.aux5 Struct50.fin (Struct50.fn274 H)) (Struct50.fn274 (Bool ⊕ Unit))).mono (by simp; omega)

lemma elimAdd_le_add_one (h β ld : ℕ) (s : Tri) : elimAddOne h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [elimAddOne]

variable {r : (R → F) → ℕ} (hr : AlgPowAdd Γ c r) (f3 : UniformBounds z H → R)
include hr

lemma algPow_mul_add_mul2 : AlgPowAdd Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, oneLtAnd β ld (r ω) (fun i => ω (f3 i)) i :=
  algPow_mul_add_mul_add_eq_gt hr f3 (fun i n t => if i.1.1 < n ∧ t = 1 then elimAddOne (card H) β ld (elimSomeEq i.2) else 0) struct_card_add_uniformBounds
    fun i n t => by split_ifs; exacts [elimAdd_le_add_one .., zero_le]

lemma algPow_mul_add_mul_card_add_one (i : UniformBounds z H) : AlgPowAdd Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => offPart (oneLtAnd β ld (r ω) fun i => ω (f3 i)) i :=
  algPow_mul_add_mul_add_eq_gt hr f3 (fun i' n t => if Fintype.equivFin _ i' < Fintype.equivFin _ i then
    (if i'.1.1 < n ∧ t = 1 then elimAddOne (card H) β ld (elimSomeEq i'.2) else 0) else 0) struct_card_add_uniformBounds
    fun i n t => by split_ifs; exacts [elimAdd_le_add_one .., zero_le, zero_le]

lemma algPow_mul_add_mul_card_add_eq (i : Option (Fin z × H)) : AlgPowAdd Γ (2 * c + 2 * card H + 2000) fun ω => fn136 (r ω) (fun i => ω (f3 i)) i := by
  rcases i with _ | j
  · have h := (hr.abs3 f3 (fun i n t => ¬ i.1.1 < n ∧ t = 1) struct_card_add_uniformBounds).map (· ≠ 0)
    exact (h.mono (by omega)).congr fun ω => by simp [fn136]
  · exact ((hr.paired (AlgPowAdd.piProd fun t => AlgPowAdd.fn70 (f3 (j, t)))).map fun s => j.1 < s.1 ∧ ¬ ExistsEqOneIffEq s.2).mono
      (by simp; omega)

lemma algPow_mul_add_mul3 (fl : G → Equiv.Perm H) (A : H → triImpBool 𝓦.W H G β ld) (memOneZeroOneUpperEnd : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : UniformBounds z H ⊕ Option (Fin z × H)) : AlgPowAdd Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => elimEqGtEqGtEq fl A memOneZeroOneUpperEnd (r ω) (fun i => ω (f3 i)) v i := by
  rcases i with i | i
  · exact (((hr.paired (AlgPowAdd.fn70 (f3 i))).paired (algPow_mul_add_mul_card_add_one (β := β) (ld := ld) hr f3 i)).map fun s =>
      eqGtMap (z := z) (fn49 fl) (fun v w => A i.1.2 (elimSomeEq i.2) v fun l => w (l.map (memOneZeroOneUpperEnd v i.1) id))
        (i.1.1 < s.1.1 ∧ s.1.2 = 1) s.2 v).mono (by omega)
  · exact ((algPow_mul_add_mul_card_add_eq hr f3 i).map fun (s : Prop) (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (indic (¬ s) : GroupRing)).mono (by omega)
end existsFintype_pow

section fn127
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {fn225 : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev elimEqGt23 (fn225 : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim fn225 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma and_eq_gt_inl {ω} (h : And3 σ (elimEqGt23 fn225 U i) ω) : And3 σ fn225 fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)

lemma o097893_eq_gt_inr_inl_eq_one {ω} (h : And3 σ (elimEqGt23 fn225 U i) ω) (c : Bool) : o097893 (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, c))

lemma sum_mulLe_uniformBounds_eq {ω} (h : And3 σ (elimEqGt23 fn225 (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, mulLe (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  have k : ∀ o, mulLe (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) ≤
      ∑ c : Bool, o097893 fun j : Fin z × H => ω (.inr ((o, j), .inl c)) = 1 := fun o =>
    (o097893_le_o097893 fun _ h => h.2).trans_eq (by simp only [o097893_eq_sum_one]; exact Fintype.sum_prod_type_right _)
  refine (sum_le_sum fun o _ => k o).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ σ fun c _ => ?_).trans_eq (by simp)
  exact (o097893_eq_sum_o097893_eq_gt fun u : X' × Fin z × H => ω (.inr (u, .inl c)) = 1).ge.trans (o097893_eq_gt_inr_inl_eq_one h c)

lemma aux137 {β ld : ℕ} {ω} (h : And3 σ (elimEqGt23 fn225 (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, oneLtAnd β ld (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  have k := sum_mulLe_uniformBounds_eq h r
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 4 * card H * (2 * β * card H) ^ 2 * z *
        mulLe (r o) fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) := sum_le_sum fun o _ => by
        refine ((Nat.pow_le_pow_left (le_mul_mul_add _) 2).trans add_sq_le).trans ?_
        have := (le_mul_mul (r := r o) fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))).trans
          (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (hr o)))
        generalize mulLe (r o) (fun i : UniformBounds z H => ω (.inr ((o, i.1), i.2))) = f at this ⊢
        rw [mul_add, mul_pow _ f]
        have := Nat.mul_le_mul_left (2 * (2 * β * card H) ^ 2 * f) this
        nlinarith
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ k).trans_eq (by ring)) _
end fn127

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def FinOneLt {W Λ : Type} {z β : ℕ} (memOneZeroOneUpperEnd : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (memOneZeroOneUpperEnd v u (true, t)) = x (v + u.2) (memOneZeroOneUpperEnd (v + u.2) u (false, t))

theorem card_le_card_add (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : FintypeZeroFinFintype) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (fn225 : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.fn286 → 𝒜.W) → GroupRing) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (memOneZeroOneUpperEnd : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.IsValid → 𝒜.k < 𝒜.km →
    ExistsImpBoolAdd 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → EqSomeImpLeOne 𝒜.P 𝒜.k 𝒜.f fn225 V → (∀ o, AlgPowAdd 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.fn65 c' ≤ 𝒜.nb →
    (∀ κ, And3 𝒜.σ₁ fn225 κ → ∑ o, (r o κ + 1) ≤ N') →
    Imp4 𝒜 c N (And3 𝒜.σ₁ fn225) V (fun κ a => indic (q κ a ∧ ∀ o, FinOneLt memOneZeroOneUpperEnd (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (elimEqGtElimEq : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.fn286 → 𝒜.W) → GroupRing) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ EqSomeImpLeOne 𝒜.P (𝒜.k + 1) 𝒜.f elimEqGtElimEq V' ∧
      (∀ ω, And3 𝒜.σ₁ elimEqGtElimEq ω → And3 𝒜.σ₁ fn225 fun i => ω (ι i)) ∧ (∀ o, AlgPowAdd 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, And3 𝒜.σ₁ elimEqGtElimEq ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      Imp4 (𝒜.next 1) c' (N + c' * N') (And3 𝒜.σ₁ elimEqGtElimEq) V' fun ω (a : X → Λ' → 𝒜.W) =>
        indic (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, ImpEq (condOneDef fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = card H * (ld + 1 + 4 * β * card H) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = card H * (card H * card G * L + 4 * card H + 1) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ +
    8 * card H * (2 * β * card H) ^ 2 := ⟨_, rfl⟩
  refine ⟨c', by omega, fun 𝒜 X X' R Λ _ _ _ _ ε fn225 V q r memOneZeroOneUpperEnd N N' ok hk hH hR hr hz h1 h2 hN h => ?_⟩
  choose A hA hA' using hH
  have hX : card X = card X' * card H := by rw [← Fintype.card_congr ε, Fintype.card_prod]
  have hU : card (X' × Fin 𝒜.z × H) = card X * 𝒜.z := by simp [hX]; ring
  have h6 : 𝒜.z ≤ 𝒜.Γ.fn65 c' := ((pow_one _).ge.trans pow_le11).trans (le286 (by omega))
  obtain ⟨V', hR', s1⟩ := Imp4.aux29 (U := X' × Fin 𝒜.z × H) (B := Unit) ok hk hR q
    (fun κ a u => u.2.1 < r u.1 κ → ∀ v t, a (ε (u.1, v)) (memOneZeroOneUpperEnd v u.2 (true, t)) =
      a (ε (u.1, v + u.2.2)) (memOneZeroOneUpperEnd (v + u.2.2) u.2 (false, t)))
    (fun κ a u s => if u.2.1 < r u.1 κ then
      sumImpFinCardImp (𝓦 := (𝒜.next 1).addAbbrevFintypeZero) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (memOneZeroOneUpperEnd v u.2 t)) s else indic (s = none))
    (fun κ a u => eqEq10 (u.2.1 < r u.1 κ)
      (sumImpFinCardImp (𝓦 := (𝒜.next 1).addAbbrevFintypeZero) fl (A u.2.2) fun v t => a (ε (u.1, v)) (memOneZeroOneUpperEnd v u.2 t)))
    (fun κ a u => by
      by_cases hu : u.2.1 < r u.1 κ
      · simp only [hu, ite_true, forall_const]
        exact ok.1 ▸ hA u.2.2 fun v t => a (ε (u.1, v)) (memOneZeroOneUpperEnd v u.2 t)
      · simpa only [hu, ite_false, false_imp_iff] using Struct6.aux32 𝒜.p)
    (fun κ a u s => by convert indic_inl_eq_indic _ _ s) (fun κ a u b => eqEq_eq_zero6 _ _) h1
    ((Nat.mul_le_mul_left _ (le286 (by omega))).trans h2) (hU ▸ (Nat.mul_le_mul_left _ h6).trans h2)
    (h.congr fun κ a => by simp only [prod_indic_eq_indic, indic_mul_indic_eq_indic_and, FinOneLt, Prod.forall])
  let f3 : X' → UniformBounds 𝒜.z H → R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) := fun o i => .inr ((o, i.1), i.2)
  let M : X' → (R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F) → ℕ := fun o ω =>
    ∑ i, oneLtAnd β ld (r o fun i => ω (.inl i)) (fun i => ω (f3 o i)) i
  have hM : ∀ o ω, M o ω ≤ c' * r o fun i => ω (.inl i) := fun o ω =>
    (sum_oneLt_le_card _).trans (Nat.mul_le_mul_right _ (by omega))
  have h8 : ∀ o, AlgPowAdd 𝒜.Γ c₁ (M o) := fun o => (algPow_mul_add_mul2 ((hr o).comp Sum.inl) (f3 o)).mono (by omega)
  have s2 := Imp4.imp_add_card_add_abbrevDiv_imp_eq (𝒜 := 𝒜.next 1) (Q := Unit) (en := condOneDef fl) (c₂ := 2 * card H + card (H × G) + 10)
    (U := (H × G) × Fin 𝒜.z) (C' := UniformBounds 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (N' := n₁ * N')
    (ElimTrueEq := fun ω a => indic (q (fun i => ω (.inl i)) a)) ((Struct50.aux5 (Struct50.fn274 _) Struct50.fin).mono (by omega))
    ((Struct50.aux16 struct_card_add_uniformBounds (show Struct50 𝒜.z (1 + card H + 0 + 1) (Option (Fin 𝒜.z × H)) by
      rw [Struct50, Fintype.card_option]
      exact add_le_pow_add3 (c := 1 + card H) (c' := 0) (Struct50.aux5 Struct50.fin (Struct50.fn274 H)) (pow_zero _).ge)).mono (by omega))
    (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h)) id
    (fun _ o v s => (h8 o).map fun m => (∃ c, condOneDef fl s.1 c = v) ∧ s.2 < m)
    (fun _ o v i => hc₁ ▸ algPow_mul_add_mul3 (𝓦 := (𝒜.next 1).addAbbrevFintypeZero) ((hr o).comp Sum.inl) (f3 o) fl A memOneZeroOneUpperEnd v i)
    (fun _ o ω => predAnd_card_mul_card_mul_card_mul (𝓦 := (𝒜.next 1).addAbbrevFintypeZero) fl A hA' memOneZeroOneUpperEnd (fun i => ω (f3 o i)) ((hM o ω).trans (hz ..)))
    (fun ω hω => by
      rw [Fintype.sum_unique, ← hL, ← hn₁, ← mul_sum]
      exact Nat.mul_le_mul_left _ (hN _ (and_eq_gt_inl hω)))
    (s1.congr fun ω a => by simp only [Fintype.prod_unique, Fintype.prod_prod_type (α₁ := X')]; rfl)
  refine ⟨_, _, _, _, _, V', Sum.inl, Sum.inl, M, fun v s => .inr (((), v), s), ?_, hR', fun ω => and_eq_gt_inl,
    fun o => (h8 o).mono (by omega), hM, fun ω hω => ?_,
    (s2.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)).congr fun ω a => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod _ (Bool ⊕ Unit), hU]; simp; ring_nf; rfl
  · exact (aux137 hω _ fun o => (Nat.le_mul_of_pos_left _ (by omega)).trans (hz o _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rw [Fintype.card_prod Unit, Fintype.card_unit]; omega
  · simp only [indic_mul_indic_eq_indic_and, Unique.forall_iff, id]; rfl

end NSDef4

end
end CoreLib.Counting.NSAux
