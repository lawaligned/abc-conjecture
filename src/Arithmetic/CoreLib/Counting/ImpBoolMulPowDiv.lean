module

public import Arithmetic.CoreLib.Counting.ImpBoolFinImp
public import Arithmetic.CoreLib.Counting.ExtendElimEq

@[expose] public section

namespace CoreLib.Counting.NSElimZeroCard
open Finset NSExistsFinsetLe Classical
open NSAux31 (BoolCube)
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable [V : Val] {H G α1 bool N X : Type} [Fintype H] [Fintype G] [Fintype α1] [Fintype bool] [Fintype N]
  {κ σ R l β ld J z lo hi acc D j : ℕ} {T : ImpImpImp H G bool ((Bool × Fin β) × N) (Fin ld × N)}

lemma use (hV : V.IsValid D j (j + 1)) (hd : fn163 1 T.boolImpGroupRing) (fn94 : ∀ v, fn163 1 (T.impBoolImp v))
    (hF : Pred4 H G α1 bool ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε : α1 × N ≃ BoolCube l) (v₀ : H) (i₀ : G)
    (e : Struct67 κ H α1 bool ((Bool × Fin β) × N) (BoolCube l)) {fl : G → Equiv.Perm H} (hc : ImpIffImp fl) (hβ : 0 < β)
    {B : Struct4 X J z} {I : X → Prop} (hB : B.Spec lo hi acc I) {toX : (H × (Bool × Fin β) × N → F) → X}
    (hT : ∀ s (x : α1 → _), T.eq44 fl κ s x = B.fn212 lo hi j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p : AbbrevTriEq}
    (h1 : p.e + 2 * card α1 ≤ acc * κ) (h2 : lo * card α1 ≤ p.b) (h3 : p.ζ + lo * card α1 ≤ hi * κ)
    (h4 : 804 * twistBy (card α1) R σ ≤ p.m) : ∃ A : NSAux.triImpBool (Term l) H G β ld, NSAux.ImpBoolFin D j p fl π A ∧
      ∀ s v, BoolCubeImpEqGtEq ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * twistBy (card α1) R σ) (A s v) := by
  obtain ⟨A, hA, hS⟩ := imp_bool_fin_imp ε v₀ i₀ e hd fn94 hF hc hβ
  refine ⟨A, fun x => ?_, hS⟩
  have : Nonempty (H × (Bool × Fin β) × BoolCube l) := ⟨(v₀, (false, ⟨0, hβ⟩), 0)⟩
  have hn : ∀ s, nrm D (B.fn212 lo hi j κ I (fun b => toX (fn105 ε x b)) s) ≤ 2 ^ p.m := fun s => by
    have := (mul_card hd fn94 hF fl s (X := fun (a : H × (Bool × Fin β) × BoolCube l → F) => fn105 ε fun u t k => a (u, t, k))
      fun _ _ => Unary.aux45 _).nrm_le2 hV fun q => x q.1 q.2.1 q.2.2
    rw [← hT]
    exact this.trans (pow_le_pow_right₀ one_le_two (by omega))
  have key : (∀ v t, x v (true, t) = x (π v) (false, t)) ↔ ∀ b, I (toX (fn105 ε x b)) := by
    simp only [hI, fn105, funext_iff, ε.surjective.forall, Prod.forall]
    exact ⟨fun h b v t i => h v t b i, fun h v t b i => h b v t i⟩
  rw [propext key]
  convert struct51 hB h1 h2 h3 (fun b => toX (fn105 ε x b)) hn using 2 with s
  exact (hA x s).trans (hT s _)
end

lemma impIff_eq_gt_addRight {k d : ℕ} {g : Fin d → BoolCube k} (h : Submodule.span zModDefExistsFin (Set.range g) = ⊤) :
    ImpIffImp fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' fn94
  have key : ∀ a ∈ Submodule.span zModDefExistsFin (Set.range g), ∀ v, Q (v + a) ↔ Q v := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact fun v => hQ v i
    | zero => simp
    | add a b _ _ ha hb => exact fun v => by rw [← add_assoc, hb, ha]
    | smul c a _ ha => rcases (by decide : ∀ c : zModDefExistsFin, c = 0 ∨ c = 1) c with rfl | rfl <;> simp [ha]
  simpa [fn94] using key (v' - v) (h ▸ Submodule.mem_top) v

@[reducible] def eq17 (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val := ⟨a, Unit, fun _ => j, fun _ => φ⟩
lemma struct65 (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : (eq17 j φ).Struct57 j φ :=
  ⟨(), .refl _, rfl, fun _ => rfl⟩

def addMulAddMulAdd (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h
def mulAddOneAddMul (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (addMulAddMulAdd h d β ld + 2))

lemma twistBy_mul_add_one {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    twistBy m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * dimOf (2 ^ l)) := by
  rw [dimOf, Nat.log_pow one_lt_two, ← h, twistBy]
  have h1 : c * n + (l + 1) + 1 ≤ n * ((c + 2) * (l + 1)) := by
    have := Nat.le_mul_of_pos_left (2 * (l + 1)) hn
    nlinarith [Nat.zero_le (n * c * l)]
  calc _ ≤ m * (n * ((c + 2) * (l + 1))) * (2 * (l + 1)) ^ 2 := by gcongr; omega
    _ = _ := by ring

lemma mul_le_mul_div2 {m c K : ℕ} (hc : 0 < c) (h1 : 3 * c ≤ K) (h2 : K ≤ m) : 2 * m ≤ K * (m / c) := by
  have h3 := Nat.lt_mul_div_succ m hc
  have h4 : 3 ≤ m / c := (Nat.le_div_iff_mul_le hc).2 (h1.trans h2)
  nlinarith [Nat.mul_le_mul_right (m / c) h1, Nat.mul_le_mul_left c h4]

lemma mul_div_add_mul_le_mul {m n κ K C : ℕ} (hK : 0 < K) (hC : 1 ≤ C) (h1 : 2 * m ≤ K * κ) (h2 : 2 * K ≤ n) :
    C * (m * n) / K + 2 * m ≤ C * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C * (m * n)) K
  have b := Nat.mul_le_mul_left (C * n) h1
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left m h2) hC
  nlinarith
lemma div_le {m n κ K C' E : ℕ} (hK : 0 < K) (hC : K * E ≤ C') (h1 : 2 * m ≤ K * κ) :
    C' * (m * n) / K + E * n * m ≤ C' * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C' * (m * n)) K
  have b := Nat.mul_le_mul_left (C' * n) h1
  have c := Nat.mul_le_mul_right (m * n) hC
  nlinarith

lemma mul_add_div_add {m n c : ℕ} (hn : 20 ≤ n) : m * (5 + n / 4) + 2 * (m / (4 * c)) * (c * n) ≤ m * n := by
  have a := Nat.mul_le_mul_right n (Nat.mul_div_le m (4 * c))
  have b := Nat.mul_le_mul_left m (show 2 * (5 + n / 4) ≤ n by omega)
  nlinarith

lemma add_mul_add_mul_of_exists_one (b : ℕ) : ∃ n₀, ∀ S n, 1 ≤ S → n₀ * S ^ 3 ≤ n → (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨b₀, h⟩ := @mul_add_pow_le_pow Val.fn283 5 3
  refine ⟨4 * b₀ + 4 * b + 4, fun S n hS hn => le_trans ?_ (h _ ?_)⟩
  all_goals
    have h1 : S ≤ n := (Nat.le_self_pow (by omega) S).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hn)
    have h2 : 4 * b₀ + 4 * b + 4 ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans hn
  · have h3 : n ≤ 5 * (n / 4) + 2 := by omega
    calc _ ≤ n * n * 2 := by nlinarith [Nat.mul_le_mul_right n h1, Nat.mul_le_mul_right n h2]
      _ ≤ (5 * (n / 4) + 2) * (5 * (n / 4) + 2) * (5 * (n / 4) + 2) := by gcongr; omega
      _ = _ := by ring
  · omega

lemma aux230 {Q H G bool L Y X : Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype bool] [Fintype L] [Fintype Y]
    [Nonempty Q] {J z lo hi acc D a : ℕ} (v₀ : H) {fl : G → Equiv.Perm H} {B : Q → Struct4 X J z} {I : Q → X → Prop}
    (hB : ∀ q, (B q).Spec lo hi acc (I q)) {toX : (H × L → F) → X} (hW : ∀ q j, Pred21 Y fl toX ((B q).t j))
    (nm : finOptionFin J z ↪ (bool → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card bool) + (card H + 1) * card L + 2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.Struct57 j φ → ∀ q,
      ∃ T : ImpImpImp H G bool L Y, fn163 1 T.boolImpGroupRing ∧ (∀ v, fn163 1 (T.impBoolImp v)) ∧ ∀ (α1 : Type) [Fintype α1] (κ : ℕ) s (x : α1 → _),
        T.eq44 fl κ s x = (B q).fn212 lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, x2, x3⟩ := one_eq_gt_mono (T := Q × Option H) (A := ((bool2 ⊕ bool) ⊕ H × L) ⊕ (bool2 ⊕ bool) ⊕ L ⊕ (Bool × G) × Y) (a := a)
    (fun t u => t.2.elim (inlFailEq lo hi (B t.1) (I t.1) toX nm fun i => u (.inl i))
      fun v => extendElimEq (B t.1) nm v₀ (A t.1) v fun i => u (.inr i)) (by simp; linarith)
  refine ⟨φ, fun v => ?_, fun V j hV q => ⟨eqEq13 lo hi (B q) (I q) toX nm v₀ (A q) j,
    aux524 ((x3 V j hV (q, none)).comp (g := fun u => Sum.elim u 0) ?_) fun u => ?_,
    fun v => aux524 ((x3 V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u) ?_) fun u => ?_,
    fun α1 _ κ s x => eqEq_toX_eq_gt lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, _ | w⟩, u, e⟩ := x2 v <;> simp only [e, Option.elim]
    · exact abs_inlFail_toX_abs lo hi (B q) (I q) toX nm h1 h2 _
    · refine abs_extendElim_abs_le (B q) nm v₀ (A q) (fun j => ?_) w _
      have := (hB q).1 j
      rw [abs_le]; omega
  · rintro (i | i); exacts [Unary.aux45 _, Unary.const _]
  · simp only [eqEq13, Option.elim, Sum.elim_inl]
  · rintro (i | i); exacts [Unary.const _, Unary.aux45 _]
  · simp only [eqEq13, Option.elim, Sum.elim_inr]

lemma impBool_mul_pow_div_add_mul_pow [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.IsValid D j (j + 1)) {T : ImpImpImp H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : fn163 1 T.boolImpGroupRing) (fn94 : ∀ v, fn163 1 (T.impBoolImp v)) (v₀ : H) (i₀ : G) {fl : G → Equiv.Perm H} (hc : ImpIffImp fl) (hβ : 0 < β)
    {B : Struct4 X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X} (hT : ∀ (α1 : Type) [Fintype α1] (κ : ℕ) s (x : α1 → _),
      T.eq44 fl κ s x = B.fn212 ((C + b) * n) (C' * n) j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : mulAddOneAddMul (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n) (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : Counting.NSAux.triImpBool (Term l) H G β ld,
      Counting.NSAux.ImpBoolFin D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * dimOf (2 ^ l)⟩ fl π A ∧
        ∀ s v, BoolCubeImpEqGtEq (K * 2 ^ l * dimOf (2 ^ l)) (A s v) := by
  unfold mulAddOneAddMul at hK
  obtain ⟨m, hm⟩ := hm
  have h6 : 0 < n := by omega
  have hK0 : 0 < K := by omega
  have hH : 0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  replace hm : m * n = 2 ^ l := by rw [hm, mul_comm]
  have h8 : K ≤ m := Nat.le_of_mul_le_mul_right (hm ▸ hl) h6
  have hc' : 0 < 4 * (card H * (2 * β)) := by positivity
  have hκ := mul_le_mul_div2 hc' (K := K) (by rw [show 3 * (4 * (card H * (2 * β))) = 24 * β * card H by ring]; omega) h8
  have hu := twistBy_mul_add_one (c := addMulAddMulAdd (card H) (card G) β ld) h6 hm
  have hlg : 2 ^ l ≤ 2 ^ l * dimOf (2 ^ l) := Nat.le_mul_of_pos_right _ (by unfold dimOf; positivity)
  let ε : Fin m × Fin n ≃ BoolCube l := Fintype.equivOfCardEq (by simpa using hm)
  obtain ⟨e⟩ : Nonempty (Struct67 (m / (4 * (card H * (2 * β)))) H (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n)
      (BoolCube l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hm, mul_assoc] using mul_add_div_add (m := m) (n := n) (c := card H * (2 * β)) (by omega))
  have fn218 : Pred4 H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m / (4 * (card H * (2 * β)))) (l + 1) (addMulAddMulAdd (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hm]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h6)
    · have := Nat.le_mul_of_pos_right (card H) h6
      have := Nat.div_le_self n 4
      simp [addMulAddMulAdd]
      nlinarith
  have hs := Nat.mul_le_mul_right (2 ^ l * dimOf (2 ^ l)) ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) hlg
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨R, r1, r2⟩ := use hV hd fn94 fn218 ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * dimOf (2 ^ l)⟩)
    (by simpa [← hm] using mul_div_add_mul_le_mul hK0 hC hκ hn) (le_of_eq (by simp only [← hm, Fintype.card_fin]; ring))
    (by simpa [← hm] using div_le (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨R, r1, fun s v => aux523 (r2 s v) (by rw [Fintype.card_fin]; omega)⟩

theorem impBool_mul_pow_div {k d β ld b K C C' n J : ℕ} {g : Fin d → BoolCube k} (hd : 0 < d) (hβ : 0 < β)
    (hg : Submodule.span zModDefExistsFin (Set.range g) = ⊤) {dec : ∀ (π : Equiv.Perm (BoolCube k)), DecidablePred
      fun x : BoolCube k → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) => ∀ v, (x v).2 = (x (π v)).1}
    {addLePow : DecidableEq (BoolCube k)} {oneLeField2 : Fintype (BoolCube k × Fin d)} {mulFieldLeField : DecidableEq (BoolCube k × Fin d)}
    (h : ∀ π : Equiv.Perm (BoolCube k), ExistsFinImpFinImp (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@ExistsImpFin _ (BoolCube k × Fin d) Pi.instFintype addLePow oneLeField2 mulFieldLeField _ (fun p c => cond c (p.1 + g p.2) p.1) fun _ => ld * n)
      J ((C + b) * n) (C' * n) (C * n) (b * n))
    (hK : mulAddOneAddMul (2 ^ k) d β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (tendstoAtTop : J + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4)) :
    ∃ φ : (Fin (K * n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧
      ∀ (V : Val) (D j l : ℕ), V.Struct57 j φ → (C + C' + b) * n ≤ D → n ∣ 2 ^ l → K * n ≤ 2 ^ l → ∀ q : BoolCube k,
        ∃ A : Counting.NSAux.triImpBool (Term l) (BoolCube k) (Fin d) β ld,
          Counting.NSAux.ImpBoolFin D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * dimOf (2 ^ l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, BoolCubeImpEqGtEq (K * 2 ^ l * dimOf (2 ^ l)) (A s v) ∧
          ∀ a, SupportedBetween j (j + 1) (A s v a) ∧ nrm D (A s v a) ≤ 2 ^ (2 * (K * 2 ^ l * dimOf (2 ^ l))) := by
  rw [show (Pi.instFintype : Fintype (BoolCube k)) = fintypeInst from Subsingleton.elim _ _] at h
  choose B hG hB using fun q : BoolCube k => and_spec (h (.addRight q)) (le_of_eq (add_mul ..))
  let eβ : (Fin β × Fin n → F) ≃ Fin (2 ^ (β * n)) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨x4, hI⟩ : ∃ x4 : ((Bool × Fin β) × Fin n → F) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)),
      ∀ y y', (x4 y).2 = (x4 y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (eβ fun p => y ((false, p.1), p.2), eβ fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [eβ.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩ : Nonempty (finOptionFin J (b * n) ↪ (Fin (n / 4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using tendstoAtTop)
  obtain ⟨φ, x2, x3⟩ := aux230 (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j => pred_eq_gt_eq_gt (Y := Fin ld × Fin n) (fl := fun i => Equiv.addRight (g i)) (hG q j) (by simp) x4) nm
    (by gcongr; omega) (by rw [← add_mul]; gcongr; omega) (by
      unfold mulAddOneAddMul at hK
      have h6 : 0 < n := by omega
      have h1 := Nat.mul_le_mul_right n
        (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β + 2 * d * ld ≤ K by omega)
      have h2 := Nat.le_mul_of_pos_right (2 ^ k * (2 ^ k + 1)) h6
      have h3 := Nat.div_le_self n 4
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun, ZMod.card]
      linarith)
  refine ⟨φ, x2, fun V D j l hV hD hm hl q => ?_⟩
  have ok : (eq17 j φ).IsValid D j (j + 1) := fun _ =>
    ⟨le_rfl, j.lt_succ_self, fun v => (x2 v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, t1, t2, x5⟩ := x3 _ j (struct65 j φ) q
  obtain ⟨R, r1, r2⟩ := impBool_mul_pow_div_add_mul_pow (V := eq17 j φ) ok t1 t2 0 ⟨0, hd⟩ (impIff_eq_gt_addRight hg) hβ (hB q)
    (toX := fun y v => x4 fun l => y (v, l)) x5 (π := (· + q))
    (fun y => forall_congr' fun v => hI _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨R, r1, fun s v => ⟨fn163.lift' (V := eq17 j φ) (fun _ => hV) (r2 s v), fun a =>
    ⟨fn163.f670928 (V := eq17 j φ) (r2 s v) ok fun p => a p.1 p.2,
      fn163.nrm_le2 (V := eq17 j φ) (r2 s v) ok fun p => a p.1 p.2⟩⟩⟩

end
end CoreLib.Counting.NSElimZeroCard
