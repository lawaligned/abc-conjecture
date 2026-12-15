module

public import Arithmetic.CoreLib.NSEq.GeodPtTheoremLe

@[expose] public section

open Set Filter Topology

namespace CoreLib

namespace NSEq29

theorem imp_exists_le_imp {P : ℕ → Type} (G : ∀ n, ImpZero (P n)) (o : ∀ n, P n) (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : ImpZero Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.geodPt p q r) = (G n).geodPt (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  classical
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  have bdd : ∀ p q : Q, ∃ b, ∀ n, (G n).d (p.1 n) (q.1 n) ≤ b := fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ =>
    ⟨b + b', fun n => ((G n).le_add4 _ (o n) _).trans (add_le_add ((G n).eq137 _ _ ▸ hb n) (hb' n))⟩
  obtain ⟨F, hF, -⟩ := ImpZeroImp.aux232 𝒰 (fun n => (G n).pullback fun q : Q => q.1 n) fun p q =>
    (bdd p q).imp fun b hb => .of_forall fun n => by rw [ImpZeroImp.pullback_eq]; exact hb n
  have lim : ∀ p q : Q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa only [ImpZeroImp.pullback_eq] using ImpZeroImp.tendsto_eq_gt7 hF p q
  have h8 : ∀ p q : Q, ∀ r ∈ Icc (0 : ℝ) 1, ∃ b, ∀ n, (G n).d (o n) ((G n).geodPt (p.1 n) (q.1 n) r) ≤ b :=
    fun p q r hr => by
      obtain ⟨b, hb⟩ := p.2
      obtain ⟨b', hb'⟩ := bdd p q
      refine ⟨b + b', fun n => ((G n).le_add4 _ (p.1 n) _).trans (add_le_add (hb n) ?_)⟩
      rw [((G n).memIccZero _ _ r hr).1]
      exact (mul_le_of_le_one_left ((G n).zero_le22 _ _) hr.2).trans (hb' n)
  let geodPt : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).geodPt (p.1 n) (q.1 n) r, h8 p q r hr⟩ else p
  have h6 : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (geodPt p q r).1 n = (G n).geodPt (p.1 n) (q.1 n) r := fun n p q r hr => by
    simp only [geodPt, dite_eq_left hr]
  refine ⟨Q, ⟨F, geodPt, fun p q r hr => ⟨?_, ?_⟩⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩, h6, lim⟩
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul r).congr fun n => ?_)
    rw [h6 n p q r hr, ((G n).memIccZero _ _ r hr).1]
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul (1 - r)).congr fun n => ?_)
    rw [h6 n p q r hr, ((G n).memIccZero _ _ r hr).2]

variable {Λ P : Type} {pos : Λ → Plane} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def addDivMul (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem addDiv_mem_icc_zero (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : addDivMul R t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [(abs_le.1 ht).1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [(abs_le.1 ht).2])⟩

theorem addDiv_sub_addDiv_mul (hR : 0 < R) (s t : ℝ) : (addDivMul R s - addDivMul R t) * (2 * R) = s - t := by
  unfold addDivMul; field_simp; ring

theorem addDiv_eq_one (hR : 0 < R) : addDivMul R R = 1 := by
  unfold addDivMul; field_simp; ring

theorem sub11 : addDivMul R (-R) = 0 := by simp [addDivMul]

theorem dist_pow_eq_pow_add (hR : 0 < R) (a b : Plane) :
    dist a b ^ 2 = (2 * R) ^ 2 * ((addDivMul R (a 0) - addDivMul R (b 0)) ^ 2 + (addDivMul R (a 1) - addDivMul R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, ← addDiv_sub_addDiv_mul hR (a 0),
    ← addDiv_sub_addDiv_mul hR (a 1)]
  ring

noncomputable def eq12 (G : ImpZero P) (k : Bool → Bool → P) (R : ℝ) (a : Plane) : P :=
  geodPtTheoremLe G (k false false) (k true false) (k true true) (k false true) (addDivMul R (a 0)) (addDivMul R (a 1))

def fn52 (pos : Λ → Plane) (c : Bool → Bool → Λ) (G : ImpZero P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem eq_and_eq {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h' := (hc i j).symm.trans ((congrArg pos h).trans (hc i' j'))
  have h0 : (if i then R else -R) = if i' then R else -R := congrArg (· 0) h'
  have h1 : (if j then R else -R) = if j' then R else -R := congrArg (· 1) h'
  constructor
  · cases i <;> cases i' <;> simp at h0 ⊢ <;> linarith
  · cases j <;> cases j' <;> simp at h1 ⊢ <;> linarith

theorem fn52.fn110 {G : ImpZero P} {ι : Λ → P} (h : fn52 pos c G ι) (i j : Bool) {p : Λ} (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) := by
  refine h _ _ fun i' j' he => hp ?_
  obtain ⟨rfl, rfl⟩ := eq_and_eq hR hc (congrArg Prod.fst he)
  exact congrArg Prod.snd he

theorem dist_pos_pow_eq (i j : Bool) (a : Plane) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 * (((if i then 1 else 0) - addDivMul R (a 0)) ^ 2 + ((if j then 1 else 0) - addDivMul R (a 1)) ^ 2) := by
  rw [dist_pow_eq_pow_add hR, hc]
  cases i <;> cases j <;> simp [addDiv_eq_one hR, sub11]

theorem fn52.fn192 {G : ImpZero P} {ι : Λ → P} (h : fn52 pos c G ι) {i j i' j' : Bool} (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.fn110 hR hc i j fun he => hij ?_).trans (le_of_sq_le_sq ?_ (by positivity))
  · obtain ⟨rfl, rfl⟩ := eq_and_eq hR hc he
    cases i <;> cases j <;> rfl
  · rw [dist_pos_pow_eq hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [addDiv_eq_one hR, sub11] at hij ⊢

theorem fn52.eq_gt_eq_gt_le_abs_zero {G : ImpZero P} {ι : Λ → P} (h : fn52 pos c G ι) {a a' : Plane} (ha : ∀ i, |a i| ≤ R)
    (ha' : ∀ i, |a' i| ≤ R) :
    G.d (eq12 G (fun i j => ι (c i j)) R a) (eq12 G (fun i j => ι (c i j)) R a') ≤ |a 0 - a' 0| + |a 1 - a' 1| := by
  refine (geodPt_le_abs_sub (L := 2 * R) (h.fn192 hR hc (by simp)) (h.fn192 hR hc (by simp)) (h.fn192 hR hc (by simp))
    (h.fn192 hR hc (by simp)) (addDiv_mem_icc_zero hR (ha 0)) (addDiv_mem_icc_zero hR (ha 1)) (addDiv_mem_icc_zero hR (ha' 0))
    (addDiv_mem_icc_zero hR (ha' 1))).trans_eq ?_
  rw [← addDiv_sub_addDiv_mul hR (a 0), ← addDiv_sub_addDiv_mul hR (a 1), abs_mul _ (2 * R), abs_mul _ (2 * R),
    abs_of_pos (show 0 < 2 * R by positivity)]

theorem fn52.eq_eq4 {G : ImpZero P} {ι : Λ → P} (h : fn52 pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)))
    {a : Plane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (eq12 G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq : EqPowEq G.toImpZeroImp (2 * R) (ι (c false false)) (ι (c true false)) (ι (c true true)) (ι (c false true)) :=
    eqPow2 _ (h.fn192 hR hc (by simp)) (h.fn192 hR hc (by simp)) (h.fn192 hR hc (by simp))
      (h.fn192 hR hc (by simp)) (by rw [G.eq137 (ι (c false false))]; linarith)
  have imp2 : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 *
      (((if i then 1 else 0) - addDivMul R (pos p 0)) ^ 2 + ((if j then 1 else 0) - addDivMul R (pos p 1)) ^ 2) := fun i j => by
    by_cases he : p = c (!i) (!j)
    · have diag : G.d (ι (c i j)) (ι (c (!i) (!j))) ^ 2 = 2 * (2 * R) ^ 2 := by
        cases i <;> cases j
        exacts [sq.ac, G.eq137 _ _ ▸ sq.field34, sq.field34, G.eq137 _ _ ▸ sq.ac]
      rw [he, diag, hc]
      cases i <;> cases j <;> simp [addDiv_eq_one hR, sub11] <;> linarith
    · rw [← dist_pos_pow_eq hR hc]
      exact pow_le_pow_left₀ (G.zero_le22 _ _) (h.fn110 hR hc i j he) 2
  refine (sq_eq_sq₀ (G.zero_le22 _ _) dist_nonneg).1 ?_
  rw [dist_pow_eq_pow_add hR]
  exact sq.geodPt_pow_eq_pow ⟨by simpa using imp2 false false, by simpa using imp2 true false, by simpa using imp2 true true,
    by simpa using imp2 false true⟩ (addDiv_mem_icc_zero hR (hp 0)) (addDiv_mem_icc_zero hR (hp 1)) (addDiv_mem_icc_zero hR (ha 0)) (addDiv_mem_icc_zero hR (ha 1))

theorem fn52.bound {G : ImpZero P} {ι : Λ → P} (h : fn52 pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases he : p = c true true
  · have := G.le_add4 (ι (c false false)) (ι (c true false)) (ι (c true true))
    have h₁ := h.fn192 hR hc (i := false) (j := false) (i' := true) (j' := false) (by simp)
    have h₂ := h.fn192 hR hc (i := true) (j := false) (i' := true) (j' := true) (by simp)
    rw [he]
    linarith [dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.fn110 hR hc false false he]

theorem tendsto_eq_gt_eq {P : ℕ → Type} (G : ∀ n, ImpZero (P n)) (ι : ∀ n, Λ → P n) (h : ∀ n, fn52 pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) + (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : Plane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (eq12 (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hsurj, h6, hlim⟩ := imp_exists_le_imp G (fun n => ι n (c false false)) (hyperfilter ℕ)
  choose ι' hι using fun p => hsurj (fun n => ι n p) ⟨_, fun n => (h n).bound hR hc p⟩
  have short : fn52 pos c H ι' := fun p q hpq =>
    le_of_tendsto' (hlim _ _) fun n => by rw [hι, hι]; exact h n p q hpq
  have full : 4 * √2 * R - 0 ≤
      H.d (ι' (c true true)) (ι' (c false false)) + H.d (ι' (c true false)) (ι' (c false true)) :=
    le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
      ((hlim _ _).add (hlim _ _)) fun n => by simpa only [hι] using hd n
  rw [← short.eq_eq4 hR hc (by linarith) ha hp]
  refine (hlim _ _).congr fun n => ?_
  simp only [eq12, geodPtTheoremLe, h6 n _ _ _ (addDiv_mem_icc_zero hR (ha 0)), h6 n _ _ _ (addDiv_mem_icc_zero hR (ha 1)), hι]

end

end NSEq29

end CoreLib
