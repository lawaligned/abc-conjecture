import Arithmetic.ExplicitBounds.NSAddLePow.SumFieldPderivInr

section

noncomputable section
namespace ExplicitBounds2.NS393.NSAddLePow
open Arithmetic2 MvPolynomial CoreLib CoreLib.JetTheory.Jet Arithmetic2.V NS393.Zero4 Arithmetic2.V.EffectiveForm
  MvPolynomialPolynomialMvPolynomial
open CoreLib.ModP (Fbar)

theorem mul_pow_mul_pow_eq_mul_pow {S : Type} [CommRing S] {U Λ : Sˣ} {P P' X π β : S} {a a' : ℤ} {l θ N : ℕ}
    (hP : IsUnit P)
    (h₁ : P * (U ^ a : Sˣ) * π = P' * (U ^ a' : Sˣ))
    (h₂ : P ^ l * β = X * P' ^ l * (U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) : Sˣ)) :
        β * Λ ^ θ * U ^ N = X * π ^ l := by
  refine (((hP.mul (U ^ a).isUnit).pow l).mul_right_inj).1 ?_
  have e : U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) * ((U ^ a) ^ l * U ^ N * Λ ^ θ) =
      (U ^ a') ^ l := by
    rw [zpow_neg, zpow_natCast, mul_mul_mul_comm, inv_mul_cancel, mul_one, ← zpow_natCast,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 1
    ring
  generalize U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) = Z at h₂ e
  have e' := congrArg Units.val e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at e'
  rw [mul_left_comm _ X, ← mul_pow, h₁, mul_pow, mul_pow, ← e']
  linear_combination (((U ^ a : Sˣ) : S) ^ l * U ^ N * Λ ^ θ) * h₂

theorem factPrime79 : FactPrimeImpFieldMatrix := by
  classical
  intro hS _ x2 x3 hT σ γ Φ ψ _ _ s r r' K δ l y l' 𝓛 𝓜 𝒩 j I D W hr hK hy hl x4 p _ hp c hc
      Ω _ _ T Θ v x5 hinj
  have h6 : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr 𝒩.ε, Fintype.card_fin, Fintype.card_fin]
  have two : 0 < 2 ^ l := by positivity
  have h8 : K * D ≤ W := Nat.mul_le_mul_right D (Nat.le_mul_of_pos_right K two)
  have K1 : 1 ≤ K := by omega
  have D2 : 2 ≤ D := by omega
  have h9 : D ≤ W := (Nat.le_mul_of_pos_left D K1).trans h8
  have h10 : W ≤ K * W := Nat.le_mul_of_pos_left W K1
  have h11 : Fintype.card (σ ⊕ Fin r) * (D + 1) ≤ 2 * W :=
      (Nat.mul_le_mul h6 (by omega : D + 1 ≤ 2 * D)).trans (by linarith)
  let φ := WittVector.map (p := p) (algebraMap (Fbar p) Ω)
  let cc := WittVector.constantCoeff (p := p) (R := Ω)
  have name : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (v : Φ → S) (o : Option Φ),
      f (o.elim 0 v) = o.elim 0 (f ∘ v) := fun f v o => o.rec (map_zero f) fun _ => rfl
  obtain ⟨⟨-, a₂, a₃, -, a₅, -⟩, ⟨-, -, -, a₇, -⟩, a₈⟩ := x4 _ _ T Θ v (memAeval_eq_gt φ hc) x5
  obtain ⟨⟨b₁, -, b₃, b₄, h14, b₆⟩, ⟨-, -, x6, -, b₈, x7⟩, -⟩ :=
    x4 _ _ _ _ _ (memAeval_eq_gt cc (memAeval_eq_gt φ hc)) (isUnit6 cc x5)
  simp only [ImpFinImpFinImp.map, ← name cc] at a₂ a₃ a₅ a₇ b₁ b₃ b₄ h14 b₆ x6 b₈ x7
  set x : WittPt p (σ ⊕ Fin r) Ω := fun l => (𝒩.name.x l).elim 0 v
  have h15 : ∀ P, NSEq.eval₂HomMapAlgebraMap p (Fbar p) x (NSAlgOfSize.NSAndJumpOne.subst (c ∘ j) P) =
      field3 (φ ∘ c ∘ j) x P := eval₂_subst_eq_field φ _ x
  obtain ⟨Q, hQ⟩ := x2 p (Fbar p) σ (Fin r)
      (fun i => NSAlgOfSize.NSAndJumpOne.subst (c ∘ j) (𝓛.ρ i)) K δ l y
      (by simpa using hr) h6
    (fun i => by
      have := (a₃ i).2
      rwa [Function.comp_assoc, ← subst_map_eq_subst, totalDegree, support_map_of_injective _
        (WittVector.map_injective _ (algebraMap (Fbar p) Ω).injective)] at this)
    ((mul_comm _ _).trans_le ((Nat.mul_le_mul (Nat.le_mul_of_pos_left _ K1) D2).trans hp.le)) hy
  rw [Fintype.card_fin, ← hl] at hQ
  let P : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
      Sum.elim (fun i => rename (Sum.map id .inl) (𝓛.R i)) 𝓛.ρ
  have mem : ∀ i, Sum.inl i ∉ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) →
      i ∉ Finset.univ.map 𝓛.e := fun i h h' => h (by simpa using h')
  have x8 := x3 p (2 ^ l) (Fbar p) Ω _ _ (Finset.univ.map (𝓛.e.trans Function.Embedding.inl))
    (fun i => NSAlgOfSize.NSAndJumpOne.subst (c ∘ j) (P i)) x
        (fun l k => (x l).coeff 0 * cc ((𝒩.name.A l k).elim 0 v))
    (by
      rintro (i | i) hi k _ <;> rw [h15] <;> refine congrArg (WittVector.coeff · k) ?_
      exacts [(field_rename_map_inl _ _ _).trans (a₅ i (mem i hi)), (a₃ i).1])
    (by
      have e : ∀ P, aeval
          (fun l => (x l).coeff 0) (NSAlgOfSize.NSAndJumpOne.subst
              (WittVector.constantCoeff ∘ c ∘ j) P) =
          field3 ((cc ∘ φ ∘ c) ∘ j) (fun l => cc (x l)) P := eval₂_subst_eq_field _ _ _
      simp only [Not_memAevalEq, subst_map_eq_subst, pderiv_subst_eq_subst_pderiv_inr, e]
      refine ⟨?_, fun w h₀ h => eq_zero58 b₄
        (congrFun (Matrix.eq_zero_of_mulVec_eq_zero b₆.ne_zero (v := fun i => w (.inl i))
            (funext fun i => ?_))) fun i => ?_⟩
      · rintro (i | i) hi
        exacts [(field_rename_map_inl _ _ _).trans (h14 i (mem i hi)), (b₃ i).1]
      · by_cases hi : i ∈ Finset.univ.map 𝓛.e
        · simpa [Matrix.mulVec, dotProduct, -Finset.mem_map, hi] using h₀ (.inl i)
              (by simpa using hi)
        · have := h (.inl i) (by simpa using hi)
          simp only [mul_comm (w _)] at this
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hi]
          exact (sum_field_pderiv_inr _ _ _ _).symm.trans this
      · exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h (.inr i) (by simp)))
    (by
      have ex : ∀ l : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))), ∃ i,
          .inl (𝓛.e i) = l.1 :=
        fun l => let ⟨i, _, h⟩ := Finset.mem_map.1 l.2; ⟨i, h⟩
      choose g hg using ex
      let G : (VarT fun _ : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) =>
        2 ^ l + 1) → VarT fun _ : Fin 𝓛.s => 2 ^ l + 1 := fun w => ⟨(g w.1.1, w.1.2), w.2⟩
      have inj : Function.Injective G := fun w w' h => Subtype.ext (Prod.ext
        (Subtype.ext ((hg _).symm.trans ((congrArg (fun t => Sum.inl (𝓛.e t.1.1)) h).trans (hg _))))
            (congrArg (·.1.2) h))
      intro A A' h
      refine rename_injective G inj (hinj ?_)
      have e : (fun w => (T w.1.1).coeff w.1.2) ∘ G = fun w => (x w.1.1).coeff w.1.2 :=
        funext fun w => congrArg (·.coeff w.1.2) ((a₂ _).symm.trans (congrArg x (hg _)))
      rw [ev, aeval_rename, aeval_rename, e]
      exact h)
    (by
      simp only [pderiv_subst_eq_subst_pderiv_inr, h15]
      rintro (i | i) hi k
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (field_eq_field_eq cc _ _ _)).trans
          ((sum_field_pderiv_inr _ _ _ _).trans (b₈ k i (mem i hi)))
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (field_eq_field_eq cc _ _ _)).trans
            (x6 k i))
  obtain ⟨Q', x9, x10, hR⟩ := hT p (2 ^ l) (Fbar p) Ω σ _ r' r D W l' _ Q x
      (fun l k => cc ((𝒩.name.A l k).elim 0 v))
    (fun q => (𝒩.name.ν q.1 q.2).elim 0 v) hQ (fun i => (h15 _).trans (a₃ i).1)
    (by
      refine ne_of_eq_of_ne ?_ b₄.ne_zero
      exact (eval₂_comp_left cc φ x _).trans
          ((eval₂_eqGt_eq_gt _ _ _ _).trans (eval₂_eqGt_eq_gt (RingHom.id Ω) _ _ _).symm))
    (fun l => (b₁ l).ne_zero) x8
    (fun i a => by
      simp only [pderiv_subst_eq_subst_pderiv_inr, h15, mul_assoc]
      exact (map_sum cc _ _).symm.trans ((congrArg cc (a₇ a i)).trans (map_zero cc)))
    (eq_sum_eq x7)
  obtain ⟨-, -, -, gen, -, -, -, sub⟩ := hS p (Fbar p) (2 ^ l + 1) Φ Ω v
  have ins : ∀ o : Option Φ, NSCommRingFin.LtCoeffMem p (Fbar p) (2 ^ l + 1) v (1 : ℕ) (o.elim 0 v) :=
      fun o =>
    o.rec (fun _ _ => by simp) fun a => by simpa using gen a
  obtain ⟨Q₀, x11, e₁⟩ := sub _ (Sum.elim x fun q => (𝒩.name.ν q.1 q.2).elim 0 v) 1 _
    (fun i => i.rec (fun _ => ins _) fun _ => ins _) ⟨Q', x9, rfl⟩
  change ev _ _ v Q₀ = ev _ _ _ Q' at e₁
  refine ⟨Q₀, mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 x11 a ha).trans ?_, e₁ ▸ x10, fun f => ?_⟩
  · rw [Nat.cast_one, one_mul]
    exact Nat.cast_le.2 (by linarith)
  obtain ⟨L₁, L₂, L₃⟩ := (a₈ f).1.1
  generalize hκ : 𝒩.fn282 f = κ at L₁ L₂ L₃
  have e0 : ¬ (p : ℤ) ∣ if κ.kind = 1 then κ.e κ.i₀ else 1 := fun h => by
    split_ifs at h with hk
    · exact L₃ hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ((L₁ _).trans_lt hp))
    · exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h))
  obtain ⟨R, x12, h16⟩ := hR κ.e (if κ.kind = 2 then 1 else 0) (κ.zeroAddMul D W) _ (by
    rcases (by omega : κ.kind = 0 ∨ κ.kind = 1 ∨ κ.kind = 2) with h | h | h <;> rw [Struct7.zeroAddMul, h]
    exacts [.inl ⟨L₂ h, rfl, rfl⟩, .inr (.inl ⟨⟨κ.i₀, by rwa [if_pos h] at e0⟩, rfl, rfl⟩),
        .inr (.inr ⟨rfl, rfl⟩)]) e0
  obtain ⟨R', x13, hR'⟩ := eq_gt_wittVector_mul hS
    (Sum.elim 1 fun o : Option (Fin r) => o.elim 1 fun _ => if κ.real then 2 ^ (s + r) else 1) x12
  refine ⟨R', mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 x13 a ha).trans (Nat.cast_le.2 ?_),
      fun Ω' _ _ _ _ u => ?_⟩
  · have := (Finset.sum_le_card_nsmul _ _ W fun l _ => L₁ l).trans (Nat.mul_le_mul_right W h6)
    linarith
  clear x8 hR hQ gen sub ins a₂ a₃ a₅ a₇ a₈ b₁ b₃ b₄ h14 b₆ x6 b₈ x7 mem h15 hinj hy hl
      x2 x3 hT
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap (Fbar p) Ω').injective p
  let χ := WittVector.map (p := p) (algebraMap Ω Ω')
  let cc' := WittVector.constantCoeff (p := p) (R := Ω')
  have sat := memAeval_eq_gt χ (memAeval_eq_gt φ hc)
  obtain ⟨⟨c₁, -⟩, -, c₂⟩ := x4 _ _ _ _ _ sat (isUnit6 χ x5)
  obtain ⟨⟨d₁, -, -, d₂, -⟩, ⟨-, d₃, h17, h18, -, h19⟩, x14⟩ :=
    x4 _ _ _ _ _ (memAeval_eq_gt cc' sat) (isUnit6 cc' (isUnit6 χ x5))
  obtain ⟨reg, hβ, hE⟩ := c₂ f
  obtain ⟨h20, -, h22⟩ := x14 f
  rw [hκ] at reg hβ hE h20 h22
  replace hβ := hβ.spec u
  replace hE := fun i => (hE i).spec u
  have ad := pred_eq_gt_inl κ _ h20 _ _ _ (e₀ := ((if κ.kind = 1 then κ.e κ.i₀ else 1 : ℤ) : Ω'))
      (by split_ifs <;> simp)
    (fun h => e0 ((CharP.intCast_eq_zero_iff Ω' p _).1 h))
    (fun i => (h22 i).spec fun j => Units.map (cc' : _ →* Ω') (u j)) fun a => by
      generalize (𝒩.name.map fun o => o.elim 0 (cc' ∘ χ ∘ v)) = z at d₁ d₂ d₃ h17 h18 h19
      obtain ⟨b, b', h⟩ := eq_sum_eq h19 fun i => z.V (.inl i) a
      refine ⟨b, b', fun l => sub_eq_zero.1 ((mul_eq_zero.1 (congrFun (eq_zero58 d₂
        (w := fun l => z.x l * (z.V l a - (∑ k, z.A l k * b k + ∑ a, z.ν l a * b' a)))
        (fun i => by rw [← h, sub_self, mul_zero]) fun i => ?_) l)).resolve_left (d₁ l).ne_zero)⟩
      simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← mul_assoc _ _ (b _), ← mul_assoc _ _ (b' _)]
      rw [Finset.sum_comm (γ := σ ⊕ Fin r), Finset.sum_comm (γ := σ ⊕ Fin r)]
      simp only [← Finset.sum_mul, d₃ _ i, h17 _ i, h18 _ i, zero_mul, Finset.sum_const_zero,
          add_zero, sub_zero]
  simp only [← elim_zero_oneMul_eq cc', ImpFinImpFinImp.map, ← name cc', ← name χ] at ad
  have hx : WittPt.map (algebraMap Ω Ω') x = (𝒩.name.map fun o => o.elim 0 (χ ∘ v)).x :=
      funext fun l => name χ v _
  generalize (𝒩.name.map fun o => o.elim 0 (χ ∘ v)) = z at c₁ reg hβ hE hx
  obtain ⟨E, h24⟩ : ∃ E, E = 𝒩.classes.fn22 (χ ∘ v) u f := ⟨_, rfl⟩
  have h25 : ∀ i, (𝒩.classes.z f i).elim 0 (oneMulProd (χ ∘ v) u) = E i := fun i => by rw [h24]; rfl
  simp only [h25] at hE ad
  have h₁ : E (.inl (.inl (.inl none))) = u (false, κ.real) := by
    simpa [Struct7.fn22] using hE (.inl (.inl (.inl none)))
  have h₂ := fun l => hE (.inl (.inl (.inl (some l))))
  have h₃ := fun l => hE (.inl (.inl (.inr l)))
  have h₄ : E (.inr none) = u (true, κ.real) := by simpa [Struct7.fn22] using hE (.inr none)
  have h₅ := fun j => hE (.inr (some j))
  simp only [Struct7.fn22, Struct7.mul2, one_mul, zpow_zero, mul_one] at h₂ h₃ h₅ hβ
  generalize u (false, κ.real) = U at h₁ h₂ h₃ h₅ hβ hE ad
  generalize u (true, κ.real) = Λ at h₄ hβ hE
  clear d₁ d₂ d₃ h17 h18 h19 x14 c₂ h20 h22 x4 hS name h25 sat x9 x11 x12 x13 two h8 K1 D2
      h9 h10 h11 h6 hK hr
  clear x10 e0 L₁ L₂ L₃ x5 hc hp hκ P Q
  let π : Option (Fin r) → WittVector p Ω' :=
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o)
  have h26 : ∀ j : Fin r, κ.leadDefEq z (j.natAdd s).castSucc * (U ^ κ.kindEqOne (s + j) : _ˣ) * π
      (some j) = κ.leadDefEq z (j.natAdd s).succ * (U ^ κ.kindEqOne (s + j + 1) : _ˣ) := fun j => by
    rw [← sub_add_cancel (κ.kindEqOne (s + j + 1)) (κ.kindEqOne (s + j)), zpow_add, Units.val_mul,
      ← mul_assoc (κ.leadDefEq z (j.natAdd s).succ), ← h₅]
    simp only [π, Option.elim]
    ring
  rw [e₁, Zero4.fn80, hR', h16 Ω' (fun l => E (.inl (.inl (.inl (some l)))))
    (fun l => E (.inl (.inl (.inr l)))) U (𝒩.classes.mul2 (χ ∘ v) u f)
        (fun q => E (.inl (.inr q))) π (U.isUnit.map cc').ne_zero ?_ ?_ ?_ ?_ ?_ ?_]
  · refine congrArg (_ * ev _ _ · R) (funext ?_)
    rintro ((((_ | l) | l) | q) | (_ | j)) <;> simp [← h₁, h24, π, apply_ite Int.cast] <;> rfl
  · rintro (_ | j)
    · simp only [π, h₄, Option.elim, one_mul]
      exact (Λ.isUnit.map cc').ne_zero
    · have := (reg.2.2 (j.natAdd s).succ).mul (U ^ κ.kindEqOne (s + j + 1)).isUnit
      rw [← h26] at this
      exact ((isUnit_of_mul_isUnit_right this).map cc').ne_zero
  · intro l
    rw [h₂, ← mul_assoc, mul_comm _ (z.x l), h₃, ← Units.val_mul, ← zpow_add]
    split_ifs <;> simp
  · intro l
    rw [hx, h₂, mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 3
    omega
  · intro hε a
    have hk : κ.kind ≠ 1 := fun h => hε (by rw [h]; rfl)
    rcases a with a | j
    · simpa [Struct7.fn22] using hE (.inl (.inr (none, .inl a)))
    · simpa [Struct7.fn22, hk, (reg.2.2 _).ne_zero] using hE (.inl (.inr (none, .inr j)))
  · refine (congrArg (Pred15 _ _ _) (funext fun o =>
        (map_mul cc' _ _).trans (congrArg (· * _) ?_))).mpr ad
    rcases o with _ | j <;> simp only [Option.elim, apply_ite cc', map_pow, map_ofNat, map_one]
  · have := telescope (fun j : Fin (r + 1) =>
        κ.leadDefEq z ⟨s + j, by omega⟩ * (U ^ κ.kindEqOne (s + j) : _ˣ)) _ h26
    change κ.leadDefEq z ⟨s, _⟩ * (U ^ κ.kindEqOne s : _ˣ) * _ =
        κ.leadDefEq z (Fin.last _) * (U ^ κ.kindEqOne (s + r) : _ˣ) at this
    rw [hx, show π none = Λ from (one_mul _).trans h₄]
    exact mul_pow_mul_pow_eq_mul_pow (reg.2.2 _) this hβ

end ExplicitBounds2.NS393.NSAddLePow
