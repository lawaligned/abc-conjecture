module

public import Arithmetic.CoreLib.ImpZero.GeodPtEqAbsSubAbsMul
import Arithmetic.CoreLib.NSEq.TendstoEqGtEq

@[expose] public section

open Finset Filter Topology

namespace CoreLib

theorem abs_sub_dist_abs {Λ : Type} [Fintype Λ] (pos : Λ → Plane) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ) (c : Bool → Bool → Λ)
    (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R]) (hΛ : ∀ p i, |pos p i| ≤ R) :
    ∃ γ > 0, ∀ {P : Type} (G : ImpZero P) (ι : Λ → P),
      (∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)) →
      4 * √2 * R - γ ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)) →
      ∃ Φ : Plane → P, (∀ a a' : Plane, (∀ i, |a i| ≤ R) → (∀ i, |a' i| ≤ R) →
          G.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|) ∧
        ∀ a : Plane, (∀ i, |a i| ≤ R) → ∀ p : Λ, |G.d (Φ a) (ι p) - dist a (pos p)| ≤ κ := by
  suffices h : ∃ γ > 0, ∀ (P : Type) (G : ImpZero P) (ι : Λ → P), NSEq29.fn52 pos c G ι →
      4 * √2 * R - γ ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)) →
      ∀ a : Plane, (∀ i, |a i| ≤ R) → ∀ p : Λ,
        |G.d (NSEq29.eq12 G (fun i j => ι (c i j)) R a) (ι p) - dist a (pos p)| ≤ κ by
    obtain ⟨γ, hγ, h⟩ := h
    exact ⟨γ, hγ, fun G ι hs hd => ⟨_, fun _ _ => NSEq29.fn52.eq_gt_eq_gt_le_abs_zero hR hc hs, h _ G ι hs hd⟩⟩
  by_contra! x2
  choose P G ι hs hd a ha p hp using fun n : ℕ => x2 (1 / (n + 1)) (by positivity)
  obtain ⟨q, hq⟩ : ∃ q, ∀ᶠ n in hyperfilter ℕ, p n = q :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun n => ⟨p n, rfl⟩)
  have coord : ∀ i, ∃ t ∈ Set.Icc (-R) R, Tendsto (fun n => a n i) (hyperfilter ℕ) (𝓝 t) := fun i =>
    isCompact_Icc.ultrafilter_le_nhds ((hyperfilter ℕ).map fun n => a n i)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n => abs_le.1 (ha n i))))
  choose t ht hlim using coord
  let b : Plane := WithLp.toLp 2 t
  have hb : ∀ i, |b i| ≤ R := fun i => abs_le.2 (ht i)
  have hab : Tendsto a (hyperfilter ℕ) (𝓝 b) :=
    ((PiLp.continuous_toLp 2 _).tendsto t).comp (tendsto_pi_nhds.2 hlim)
  have h6 : Tendsto (fun n => |a n 0 - b 0| + |a n 1 - b 1|) (hyperfilter ℕ) (𝓝 0) := by
    simpa using ((hlim 0).sub_const (t 0)).abs.add ((hlim 1).sub_const (t 1)).abs
  have x3 := (NSEq29.tendsto_eq_gt_eq hR hc G ι hs hd hb (hΛ q)).sub (hab.dist (tendsto_const_nhds (x := pos q)))
  have hsum := h6.add x3.abs
  rw [sub_self, abs_zero, add_zero] at hsum
  obtain ⟨n, hn, x4⟩ := (hq.and (hsum.eventually (gt_mem_nhds hκ))).exists
  have hlip := (hs n).eq_gt_eq_gt_le_abs_zero hR hc (ha n) hb
  have h₁ := (G n).le_add4 (NSEq29.eq12 (G n) (fun i j => ι n (c i j)) R (a n))
    (NSEq29.eq12 (G n) (fun i j => ι n (c i j)) R b) (ι n q)
  have h₂ := (G n).le_add4 (NSEq29.eq12 (G n) (fun i j => ι n (c i j)) R b)
    (NSEq29.eq12 (G n) (fun i j => ι n (c i j)) R (a n)) (ι n q)
  rw [(G n).eq137 (NSEq29.eq12 (G n) _ R b) (NSEq29.eq12 (G n) _ R (a n))] at h₂
  have hpn := hp n
  rw [hn] at hpn
  refine hpn.not_ge (abs_le.2 ⟨?_, ?_⟩)
  · linarith [neg_abs_le ((G n).d (NSEq29.eq12 (G n) (fun i j => ι n (c i j)) R b) (ι n q) - dist (a n) (pos q))]
  · linarith [le_abs_self ((G n).d (NSEq29.eq12 (G n) (fun i j => ι n (c i j)) R b) (ι n q) - dist (a n) (pos q))]

end CoreLib
