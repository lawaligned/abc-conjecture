import Arithmetic.V.EffectiveForm.AlgOfSize

namespace Arithmetic2.V.EffectiveForm.And3

variable {G G' : ℕ → ℕ}

theorem add_le8 (h : Arithmetic2.V.EffectiveForm.And3 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (h.2 b)

theorem ltLt (h : Arithmetic2.V.EffectiveForm.And3 G) (b : ℕ) : b < G b := by
  have := h.add_le8 b
  omega

theorem le89 (h : Arithmetic2.V.EffectiveForm.And3 G) (b : ℕ) : b ≤ G b := (h.ltLt b).le

theorem add_le_pow (h : Arithmetic2.V.EffectiveForm.And3 G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := h.ltLt (G^[i] b)
    omega

theorem le_pow7 (h : Arithmetic2.V.EffectiveForm.And3 G) (i b : ℕ) : b ≤ G^[i] b :=
  (Nat.le_add_right b i).trans (h.add_le_pow i b)

theorem pow_le_pow5 (h : Arithmetic2.V.EffectiveForm.And3 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact h.1.iterate i (hb.trans (h.le_pow7 k b'))

theorem up (h : Arithmetic2.V.EffectiveForm.And3 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (h.pow_le_pow5 hij le_rfl)

theorem pow_le_pow_add (h : Arithmetic2.V.EffectiveForm.And3 G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2)
    (hy : y ≤ G^[i] b + 2) : x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  calc x ^ y ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
        (Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)
    _ ≤ G (G^[i] b) := h.2 _

theorem pow_le_pow4 (h : Arithmetic2.V.EffectiveForm.And3 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b :=
  h.pow_le_pow_add (by omega) (by omega)

theorem pow_le_pow_add2 (h : Arithmetic2.V.EffectiveForm.And3 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    2 ^ x ≤ G^[i + 1] b :=
  h.pow_le_pow_add (by omega) (by omega)

theorem le_add14 (h : Arithmetic2.V.EffectiveForm.And3 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  calc x * y ≤ (G^[i] b + 2) ^ 2 := by nlinarith [Nat.mul_le_mul hx hy]
    _ ≤ G^[i + 1] b := h.pow_le_pow_add        le_rfl (by omega)

theorem add_le_add6 (h : Arithmetic2.V.EffectiveForm.And3 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  calc x + y ≤ (G^[i] b + 2) ^ 2 := by nlinarith
    _ ≤ G^[i + 1] b := h.pow_le_pow_add        le_rfl (by omega)

theorem factorial_le_pow_add_one (h : Arithmetic2.V.EffectiveForm.And3 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (h.pow_le_pow4 hx hx)

theorem le119 (h : Arithmetic2.V.EffectiveForm.And3 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.1 hx

theorem pow_le_pow_add3 (h : Arithmetic2.V.EffectiveForm.And3 G) (k : ℕ) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G^[k] x ≤ G^[k + i] b := by
  rw [Function.iterate_add_apply]
  exact h.pow_le_pow5 le_rfl hx

theorem le_pow9 (h : Arithmetic2.V.EffectiveForm.And3 G) (b : ℕ) : 1000 ≤ G^[2] b := by
  have h₁ : 4 ≤ G^[1] b := h.pow_le_pow_add (i := 0) (x := 2) (y := 2) (by omega) (by omega)
  exact le_trans (by norm_num) (h.pow_le_pow_add (x := 6) (y := 6) (by omega) (by omega))

theorem pow_le_pow10 (h : Arithmetic2.V.EffectiveForm.And3 G) (b : ℕ) : 10 ^ 9 ≤ G^[3] b :=
  h.pow_le_pow4 ((show 10 ≤ 1000 by norm_num).trans (h.le_pow9 b))
    ((show 9 ≤ 1000 by norm_num).trans (h.le_pow9 b))

theorem iterate (h : Arithmetic2.V.EffectiveForm.And3 G) {i : ℕ} (hi : 0 < i) : Arithmetic2.V.EffectiveForm.And3 G^[i] :=
  ⟨h.1.iterate i, fun b ↦ (h.2 b).trans (h.pow_le_pow5 (i := 1) hi le_rfl)⟩

theorem pow_le_jump4 (h : Arithmetic2.V.EffectiveForm.And3 G) {n b : ℕ} (hn : n ≤ G^[99] b) :
    G^[n] b ≤ Arithmetic2.V.EffectiveForm.jump G b :=
  h.pow_le_pow5 hn le_rfl

theorem pow_le_jump3 (h : Arithmetic2.V.EffectiveForm.And3 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[99 ^ i] b ≤ Arithmetic2.V.EffectiveForm.jump G b :=
  h.pow_le_jump4 <| h.up (h.pow_le_pow4 ((show 99 ≤ 1000 by norm_num).trans (h.le_pow9 b))
    ((hi.trans (by norm_num)).trans (h.le_pow9 b))) (by norm_num)

theorem le_jump (h : Arithmetic2.V.EffectiveForm.And3 G) (b : ℕ) : G b ≤ Arithmetic2.V.EffectiveForm.jump G b :=
  h.pow_le_jump3 (i := 0) (by norm_num) b

protected theorem jump (h : Arithmetic2.V.EffectiveForm.And3 G) : Arithmetic2.V.EffectiveForm.And3 (Arithmetic2.V.EffectiveForm.jump G) :=
  ⟨fun _ _ hb ↦ h.pow_le_pow5 (h.pow_le_pow5 le_rfl hb) hb, fun b ↦ (h.2 b).trans (h.le_jump b)⟩

theorem and_jump_pow (h : Arithmetic2.V.EffectiveForm.And3 G) (i : ℕ) : Arithmetic2.V.EffectiveForm.And3 (Arithmetic2.V.EffectiveForm.jump^[i] G) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.jump

theorem jump_pow_le_jump (h : Arithmetic2.V.EffectiveForm.And3 G) (i j b : ℕ) :
    Arithmetic2.V.EffectiveForm.jump^[i] G b ≤ Arithmetic2.V.EffectiveForm.jump^[i + j] G b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans ((h.and_jump_pow _).le_jump b)

theorem le_pow_mul_add (h : Arithmetic2.V.EffectiveForm.And3 G) (k : ℕ) {i b n : ℕ} {x : ℕ → ℕ} (h₀ : x 0 ≤ G^[i] b)
    (hx : ∀ j < n, x (j + 1) ≤ G^[k] (x j)) : x n ≤ G^[k * n + i] b := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine h.up ((hx n n.lt_add_one).trans
      (h.pow_le_pow_add3 k (ih fun j hj ↦ hx j (by omega)))) ?_
    rw [Nat.mul_succ]
    omega

theorem pow_le_jump (h : Arithmetic2.V.EffectiveForm.And3 G) {b n : ℕ} {x : ℕ → ℕ} (hn : n ≤ G^[97] b)
    (h₀ : x 0 ≤ G^[99] b) (hx : ∀ j < n, x (j + 1) ≤ G^[99] (x j)) :
    G^[99] (x n) ≤ Arithmetic2.V.EffectiveForm.jump G b := by
  refine (h.pow_le_pow_add3 99 (h.le_pow_mul_add 99 h₀ hx)).trans (h.pow_le_jump4 ?_)
  have x2 (j : ℕ) (hj : 2 ≤ j) : 99 ≤ G^[j] b :=
    h.up ((show 99 ≤ 1000 by norm_num).trans (h.le_pow9 b)) hj
  have h₁ : n + 2 ≤ G^[98] b := h.add_le_add6 hn ((by norm_num : 2 ≤ 99).trans (x2 97 (by norm_num)))
  have h₂ : 99 * (n + 2) ≤ G^[99] b := h.le_add14 (x2 98 (by norm_num)) h₁
  omega

theorem lift_pow (h : Arithmetic2.V.EffectiveForm.And3 G) (i : ℕ) (hG : ∀ b, G^[99 ^ (i + 1)] b ≤ G' b) :
    Arithmetic2.V.EffectiveForm.Lift G^[99 ^ i] G' :=
  ⟨h.iterate (by positivity), fun b ↦ by rw [← Function.iterate_mul, ← pow_succ]; exact hG b⟩

theorem le268 (h : Arithmetic2.V.EffectiveForm.And3 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[99 ^ i] b ≤ G^[99 ^ j] b :=
  h.pow_le_pow5 (Nat.pow_le_pow_right (by norm_num) hij) le_rfl

theorem pow_add_one {P : (ℕ → ℕ) → Prop} (h : Arithmetic2.V.EffectiveForm.And3 G) (i : ℕ)
    (hP : ∀ G', Arithmetic2.V.EffectiveForm.Lift G^[99 ^ i] G' → P G') : Arithmetic2.V.EffectiveForm.Le2 G^[99 ^ (i + 1)] P :=
  fun _ h' ↦ hP _ (h.lift_pow i h')

theorem jump_pow_zero {P : (ℕ → ℕ) → Prop} (h : Arithmetic2.V.EffectiveForm.And3 G)
    (hP : ∀ G', Arithmetic2.V.EffectiveForm.AndJumpPow 1 G^[99 ^ 0] G' → P G') :
    Arithmetic2.V.EffectiveForm.Le2 (Arithmetic2.V.EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' ↦ hP _ ⟨h, h'⟩

end Arithmetic2.V.EffectiveForm.And3

namespace Arithmetic2.V.EffectiveForm.Le2

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem «at» {i : ℕ} (h : Arithmetic2.V.EffectiveForm.Le2 G^[99 ^ i] P) (hG : Arithmetic2.V.EffectiveForm.And3 G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.le268 hij)

theorem next {i : ℕ} (h : Arithmetic2.V.EffectiveForm.Le2 G^[99 ^ i] P) (hG : Arithmetic2.V.EffectiveForm.And3 G)
    (hi : i ≤ 99 := by norm_num) : Arithmetic2.V.EffectiveForm.Le2 (Arithmetic2.V.EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' ↦ h _ fun b ↦ (hG.pow_le_jump3 hi b).trans (by simpa using h' b)

end Arithmetic2.V.EffectiveForm.Le2

namespace Arithmetic2.V.EffectiveForm.Lift

variable {G G' : ℕ → ℕ}

theorem le (h : Arithmetic2.V.EffectiveForm.Lift G G') {i b x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99) : x ≤ G' b :=
  (h.1.up hx hi).trans (h.2 b)

theorem le119 (h : Arithmetic2.V.EffectiveForm.Lift G G') (b : ℕ) : G b ≤ G' b :=
  h.le (i := 1) le_rfl (by norm_num)

end Arithmetic2.V.EffectiveForm.Lift

namespace Arithmetic2.V.EffectiveForm.AndJumpPow

variable {G G' : ℕ → ℕ}

theorem lift3 {i : ℕ} (h : Arithmetic2.V.EffectiveForm.AndJumpPow (i + 1) G G') : Arithmetic2.V.EffectiveForm.Lift G G' :=
  ⟨h.1, fun b ↦ (h.1.pow_le_jump3 (i := 1) (by norm_num) b).trans
    ((h.1.jump_pow_le_jump 1 i b).trans (by rw [Nat.add_comm]; exact h.2 b))⟩

end Arithmetic2.V.EffectiveForm.AndJumpPow

namespace ExplicitBounds2.NSAddCardAdd

theorem andImp : Arithmetic2.V.EffectiveForm.AndImpLt := fun _ h ↦
  ⟨h.ltLt, fun i ↦ h.iterate i.succ_pos, h.jump, fun _ _ _ _ ↦ h.pow_le_pow5,
    fun _ _ _ _ hx hy ↦ ⟨h.add_le_add6 hx hy, h.le_add14 hx hy, h.pow_le_pow4 hx hy, h.pow_le_pow_add2 hx,
      h.factorial_le_pow_add_one hx, h.le119 hx⟩,
    h.pow_le_pow10, fun _ _ _ ↦ h.pow_le_jump, fun i _ hij ↦ h.lift_pow i (h.le268 hij),
    fun _ hi ↦ h.pow_le_jump3 hi, fun i j ↦ ⟨h, h.jump_pow_le_jump i j⟩,
    fun _ _ hj ↦ ⟨hj.lift3, h.jump, hj.2⟩⟩

private theorem computable_pow {G f g : ℕ → ℕ} (hG : Computable G) (hf : Computable f)
    (hg : Computable g) : Computable fun b ↦ G^[f b] (g b) :=
  (Computable.nat_rec hf hg (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun b ↦ by
    induction f b <;> simp [*, -Function.iterate_succ, Function.iterate_succ']

theorem impComputable3 : Arithmetic2.V.EffectiveForm.ImpComputableImpComputableJump := fun _ hG ↦
  computable_pow hG (computable_pow hG (Computable.const 99) Computable.id) Computable.id

end ExplicitBounds2.NSAddCardAdd
