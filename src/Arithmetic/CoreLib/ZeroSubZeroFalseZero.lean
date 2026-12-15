module

public import Arithmetic.CoreLib.ImpZero.GeodPtEqAbsSubAbsMul
public import Arithmetic.CoreLib.ImpZeroImp.PullbackEqAndStruct
import Arithmetic.CoreLib.Plane.ExistsFlat
import Arithmetic.CoreLib.Plane.DistSumSmulSum

@[expose] public section

open Finset Filter Topology

namespace CoreLib

theorem ExistsImpZeroFin.aux38 {O : MemSetImp} (h : ExistsImpZeroFin O) : ExistsFlatStruct O := by
  obtain ⟨F, hF, hlt⟩ := h
  obtain ⟨Q, G, i, rfl, hG⟩ := F.pullback_eq_and_struct hF
  refine Plane2.existsFlat (fun hno => hlt.not_ge ?_) hG
  simpa only [ImpZeroImp.pullback_eq, G.eq137 (i 2) (i 3)] using hno.add_le5 (i 0) (i 1) (i 2) (i 3)

noncomputable def zeroSubAdd (l : Fin 2 × Bool) : Plane :=
  !₂[0, -3] + EuclideanSpace.single l.1 (if l.2 then 8 else -8)

private theorem zeroSub_zero_eq_sub (b : Bool) : zeroSubAdd (0, b) = !₂[if b then 8 else -8, -3] := by
  ext i; fin_cases i <;> simp [zeroSubAdd]

private theorem zeroSub_one_eq_zero (b : Bool) : zeroSubAdd (1, b) = !₂[0, -3 + if b then 8 else -8] := by
  ext i; fin_cases i <;> simp [zeroSubAdd]

private theorem injective_zeroSub : Function.Injective zeroSubAdd := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    first | rfl | (exfalso; revert h0 h1; norm_num [zeroSubAdd])

private theorem one_lt_norm_zeroSub (l : Fin 2 × Bool) : 1 < ‖zeroSubAdd l‖ := by
  refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (zeroSubAdd l) 1)
  obtain ⟨i, b⟩ := l
  fin_cases i <;> cases b <;> norm_num [zeroSubAdd]

private theorem dist_zeroSub_one_zeroSub (b c : Bool) : dist (zeroSubAdd (1, b)) (zeroSubAdd (0, c)) ^ 2 = 128 := by
  rw [zeroSub_zero_eq_sub, zeroSub_one_eq_zero, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;> norm_num [Real.dist_eq]

private theorem zeroSub_zero_false_zero (i : Fin 3) : zeroSubAdd (![(0, false), (0, true), (1, true)] i) + !₂[0, 3] =
    (![!₂[-8, 0], !₂[8, 0], !₂[0, 8]] : Fin 3 → Plane) i := by
  ext j; fin_cases i <;> fin_cases j <;> norm_num [zeroSubAdd]

private theorem norm_zeroSub_norm_le (l : Fin 2 × Bool) : ‖zeroSubAdd l‖ ≤ 11 := by
  refine (norm_add_le ..).trans ?_
  have h := Plane2.dist_plane_le_abs 0 (-3) 0 0
  rw [show (!₂[0, 0] : Plane) = 0 by ext i; fin_cases i <;> simp, dist_zero_right] at h
  rw [PiLp.norm_single]
  split_ifs <;> norm_num at h ⊢ <;> linarith

private theorem eq_comp_le_eq {Λ Q : Type} (pos : Λ → Plane) (e : Fin 2 × Bool → Λ) (he : ∀ l, pos (e l) = zeroSubAdd l)
    (G : ImpZero Q) (ι : Λ → Q) {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hε : 0 ≤ ε) (h6 : 816 * δ ≤ ε ^ 2)
    (hd : ∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q))
    (hs : 32 - δ ^ 2 / 32 ≤ ∑ i, G.d (ι (e (i, true))) (ι (e (i, false)))) :
    ∃ F' : Flat, (∀ O, G.Struct19 O → F'.Struct19 O) ∧ F'.Pred35 ∧ ∀ (x : Struct33 Λ) (N : ℝ), x.ExistsFinsetNe N →
      (∀ v, ‖pos (x.y v)‖ ≤ 1) →
      F'.val { x with y := pos ∘ x.y } ≤ G.val { x with y := ι ∘ x.y } + (ε + 17 * δ) * N := by
  have hinj : Function.Injective e := fun l l' h => injective_zeroSub (by rw [← he, ← he, h])
  have h8 : ∀ b c, G.d (ι (e (1, b))) (ι (e (0, c))) ^ 2 ≤ 128 := fun b c => by
    rw [← dist_zeroSub_one_zeroSub b c, ← he, ← he]
    refine pow_le_pow_left₀ (G.zero_le22 ..) (hd _ _ fun i b' h => ?_) 2
    have h1 := congrArg Prod.fst (hinj (congrArg Prod.fst h))
    have h0 := congrArg Prod.fst (hinj (congrArg Prod.snd h))
    exact one_ne_zero (α := Fin 2) (h1.trans h0.symm)
  rw [Fin.sum_univ_two, G.eq137] at hs
  obtain ⟨r, hr, θ, hθ, hab, hq, x2, x3⟩ := Plane2.zero_lt_and_zero G _ _ _ _ hδ hδ1 (h8 true false) (h8 true true)
    (h8 false false) (h8 false true) hs
  obtain ⟨F', x4, x5, x6⟩ := G.eq_gt_sum_smul_of_exists_flat _ _ _ r θ hr hθ hab hq x2 _ _ _ !₂[0, 3] rfl rfl rfl (by simp)
  refine ⟨F', x5, x4, fun x N hN hx => ?_⟩
  choose l hl h9 h10 using fun v => Plane2.sum_of_exists _ (hx v)
  have h1 := x6 { x with y := ι ∘ x.y } N ε l hN hε (fun v => ⟨hl v, h9 v⟩) fun v => by
    refine (Plane2.mul_sub_mul (R := 12) (hl v) (h9 v) x3 (fun _ => G.zero_le22 ..) (fun i => ?_) fun i => ?_).trans
      (by linarith)
    · rw [h10, ← zeroSub_zero_false_zero, dist_add_right, ← he]
      refine le_of_eq_of_le ?_ (hd _ _ fun j b h => ?_)
      · fin_cases i <;> rfl
      · exact (one_lt_norm_zeroSub (j, b)).not_ge (by rw [← he, ← (Prod.mk.inj h).1]; exact hx v)
    · rw [h10, ← zeroSub_zero_false_zero, dist_add_right]
      exact (dist_le_norm_add_norm ..).trans ((add_le_add (hx v) (norm_zeroSub_norm_le _)).trans (by norm_num))
  rw [add_mul, ← add_assoc]
  refine le_trans (F'.eq_le_add_mul (x := { x with y := _ }) hN (pos ∘ x.y) (by linarith) fun v => ?_)
    (add_le_add h1 le_rfl)
  rw [F'.eqDist, ← dist_add_right _ _ !₂[0, 3], sub_add_cancel, Function.comp_apply, ← h10]
  exact Plane2.dist_sum_smul_sum (hl v) (h9 v) x3

theorem aux341 (κ : ℝ) (hκ : 0 < κ) : ∃ γ > 0, ∀ (Λ : Type) (pos : Λ → Plane) (e : Fin 2 × Bool → Λ),
    (∀ l, pos (e l) = zeroSubAdd l) → ∀ (O : MemSetImp) (G : ImpZeroImp Λ), G.Struct19 O →
      (∀ p q : Λ, (∀ i b, (p, q) ≠ (e (i, b), e (i, !b))) → G.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i, G.d (e (i, true)) (e (i, false)) →
      ∃ F' : Flat, F'.Struct19 O ∧ F'.Pred35 ∧ ∀ (x : Struct33 Λ) (N : ℝ), x.ExistsFinsetNe N → (∀ v, ‖pos (x.y v)‖ ≤ 1) →
        F'.val { x with y := pos ∘ x.y } ≤ G.val x + κ * N := by
  obtain ⟨δ, hδ, hδ1, hδ2, x2⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 2 ∧ δ ≤ κ / 34 ∧ δ ≤ (κ / 2) ^ 2 / 816 :=
    ⟨min (1 / 2) (min (κ / 34) ((κ / 2) ^ 2 / 816)), by positivity, min_le_left .., le_min_iff.1 (min_le_right ..)⟩
  refine ⟨δ ^ 2 / 32, by positivity, fun Λ pos e he O G hG hd hs => ?_⟩
  obtain ⟨Q, G', ι, rfl, hG'⟩ := G.pullback_eq_and_struct hG
  simp only [ImpZeroImp.pullback_eq] at hd hs
  obtain ⟨F', h1, h2, h3⟩ := eq_comp_le_eq pos e he G' ι hδ hδ1 (half_pos hκ).le (by linarith) hd hs
  refine ⟨F', h1 O hG', h2, fun x N hN hx => (h3 x N hN hx).trans (add_le_add le_rfl ?_)⟩
  obtain ⟨A, -, hA⟩ := hN
  exact mul_le_mul_of_nonneg_right (by linarith) ((sum_nonneg fun v _ => Real.log_natCast_nonneg _).trans hA)

end CoreLib
