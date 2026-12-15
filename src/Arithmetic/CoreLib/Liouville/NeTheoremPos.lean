module

public import Arithmetic.CoreLib.SubMulLogCard
public import Arithmetic.CoreLib.ZeroSubZeroFalseZero

@[expose] public section

open Finset Filter Topology

namespace CoreLib

open finAddFinFinOption

namespace Liouville

theorem dist_pos_le_and {κ : ℝ} (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → Plane) (e : NS3 → Λ) (π : Plane → Λ),
      Function.Injective pos ∧ (∀ l, pos (e l) = zeroSubAdd l) ∧
        ∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1 := by
  classical
  obtain ⟨t, x2, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : Plane) 1) hκ
  set S : Finset Plane := ht.toFinset ∪ univ.image zeroSubAdd
  let e : NS3 → S := fun l => ⟨zeroSubAdd l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
  have h6 : ∀ p : Plane, ∃ q : S, ‖p‖ ≤ 1 → dist p q ≤ κ ∧ ‖(q : Plane)‖ ≤ 1 := fun p => by
    by_cases hp : ‖p‖ ≤ 1
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hp))
      exact ⟨⟨q, mem_union_left _ (ht.mem_toFinset.2 hq)⟩,
        fun _ => ⟨(Metric.mem_ball.1 hpq).le, mem_closedBall_zero_iff.1 (x2 hq)⟩⟩
    · exact ⟨e (0, true), fun h => absurd h hp⟩
  choose π hπ using h6
  exact ⟨S, inferInstance, inferInstance, Subtype.val, e, π, Subtype.val_injective, fun _ => rfl, hπ⟩

theorem injective_zeroSub : Function.Injective zeroSubAdd := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  revert h0 h1
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;> norm_num [zeroSubAdd]

theorem dist_zeroSub_zero_zeroSub (b c : Bool) : dist (zeroSubAdd (0, b)) (zeroSubAdd (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq]
  cases b <;> cases c <;> simp [zeroSubAdd, Real.dist_eq] <;> norm_num

variable {Λ : Type} {pos : Λ → Plane} {e : NS3 → Λ}

def NeTheoremPos (e : NS3 → Λ) (p q : Λ) : Prop := ∀ i b, (p, q) ≠ (e (i, b), e (i, !b))

theorem neTheorem_zero_one (he : ∀ l, pos (e l) = zeroSubAdd l) (b c : Bool) : NeTheoremPos e (e (0, b)) (e (1, c)) := by
  have hinj : ∀ l l', e l = e l' → l = l' := fun l l' h => injective_zeroSub (by rw [← he, ← he, h])
  intro i b' h
  have h0 := congrArg Prod.fst (hinj _ _ (congrArg Prod.fst h))
  have h1 := congrArg Prod.fst (hinj _ _ (congrArg Prod.snd h))
  exact zero_ne_one (h0.trans h1.symm)

theorem sum_true_false_le (he : ∀ l, pos (e l) = zeroSubAdd l) (f : ImpZeroImp Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, NeTheoremPos e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have side : ∀ b c, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ 128 * s ^ 2 := fun b c => by
    have h1 := pow_le_pow_left₀ (f.zero_le22 ..) (h _ _ (neTheorem_zero_one he b c)) 2
    rwa [mul_pow, he, he, dist_zeroSub_zero_zeroSub, mul_comm] at h1
  have hq := f.aux22 (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.eq137 (e (1, true)) (e (0, false)), f.eq137 (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [side true true, side true false, side false true, side false false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

theorem defSum_le_sum_true (f : ImpZeroImp Λ) (e : NS3 → Λ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    f.val (defSumLogStruct (fn91 Q) e) ≤ (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) := by
  have h : ExistsImpEq (fn91 Q) (falseEqTrue2 (fun (i : Fin 2) b => ((i, !b) : NS3)) fun _ => Q) :=
    ExistsImpEq.sub' (fun _ x _ => x) fun _ => by simp [fn91, falseEqTrue2]
  refine (f.eq52 h e).trans_eq ?_
  rw [f.falseEqTrue2, sum_mul]
  rfl

theorem sum_true_false_le_of_exists_gt (F : Flat) {ι : Type} (l : ι → Struct33 Plane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {δ κ : ℝ}
    (hκ : 0 < κ) (h6 : ∀ i, 4 * (κ * (l i).sumLogCard) ≤ δ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → Plane) (e : NS3 → Λ)
      (π : Plane → Λ), (∀ l, pos (e l) = zeroSubAdd l) → (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : Struct33 Plane) (N v : ℝ), (∀ u, ‖x.y u‖ ≤ 1) → x.sumLogCard ≤ N →
        (∀ G : Flat, G.StructMemEqDef → G.Pred35 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : ImpZeroImp Λ, f.StructMemEqDef → (∀ p q, NeTheoremPos e p q → f.d p q ≤ dist (pos p) (pos q)) →
          ∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ ∨
          (∃ i, F.val (defSumLogStruct (l i).T (pos ∘ π ∘ (l i).y)) + δ / 4 ≤ f.val (defSumLogStruct (l i).T (π ∘ (l i).y))) ∨
          v - 2 * κ * N ≤ f.val (defSumLogStruct x.T (π ∘ x.y)) := by
  obtain ⟨γ, hγ, x2⟩ := aux341 κ hκ
  refine ⟨γ, hγ, fun Λ pos e π he hπ x N v hx hN fn94 f hf hd => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨G, hG, hG', hle⟩ := x2 Λ pos e he _ f hf hd h1.le
  have below : ∀ (z : Struct33 Plane) (M : ℝ), (∀ u, ‖z.y u‖ ≤ 1) → z.sumLogCard ≤ M →
      G.val z ≤ f.val (defSumLogStruct z.T (π ∘ z.y)) + 2 * κ * M := fun z M hz hM => by
    have hn := z.existsFinset_sumLog.mono hM
    have a := hle (defSumLogStruct z.T (π ∘ z.y)) M hn fun u => (hπ _ (hz u)).2
    have b := G.eq_le_add_mul (x := defSumLogStruct z.T (pos ∘ π ∘ z.y)) hn z.y hκ.le fun u => by
      rw [G.eqDist, dist_comm]; exact (hπ _ (hz u)).1
    have c : G.val z ≤ f.val (defSumLogStruct z.T (π ∘ z.y)) + κ * M + κ * M := b.trans (add_le_add_left a _)
    linarith
  have h8 : ∀ i, G.val (l i) ≤ F.val (l i) + δ := fun i => by
    have a : F.val (defSumLogStruct (l i).T (pos ∘ π ∘ (l i).y)) ≤ F.val (l i) + κ * (l i).sumLogCard :=
      F.eq_le_add_mul (l i).existsFinset_sumLog (pos ∘ π ∘ (l i).y) hκ.le fun u => by
        rw [F.eqDist]; exact (hπ _ (hl i u)).1
    linarith [below (l i) _ (hl i) le_rfl, h2 i, h6 i]
  linarith [fn94 G hG hG' h8, below x N hx hN]

end Liouville

end CoreLib
