module

public import Arithmetic.CoreLib.Networks.PadicNormLePow

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

private theorem existsImp20 (h : ExistsImpAndExistsImpTheoremImp S T) (h' : ExistsImpAndExistsImpTheoremImp T U) : ExistsImpAndExistsImpTheoremImp S U := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def ExistsFinImpExistsImp (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : FinImpFinsetFinImp V, ExistsImpAndExistsImpTheoremImp w.fn161 T

namespace ExistsFinImpExistsImp

theorem fn161 (z : FinImpFinsetFinImp V) : ExistsFinImpExistsImp z.fn161 := ⟨z, ExistsImpEqGtDef.aux37 _, ExistsImpEqGtDef.aux37 _⟩

theorem congr (h : ExistsFinImpExistsImp S) (e : ExistsImpAndExistsImpTheoremImp S T) : ExistsFinImpExistsImp T := let ⟨w, hw⟩ := h; ⟨w, existsImp20 hw e⟩

theorem ne_zero14 (h : ExistsFinImpExistsImp T) : T ≠ 0 := let ⟨w, hw⟩ := h; hw.1.eq52.ne_zero14 w.ne_zero47

theorem integral3 (h : ExistsFinImpExistsImp T) : Integral T := let ⟨w, hw⟩ := h; hw.2.integral3 w.integral3

private theorem eqFinEqFinOne {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    ExistsFinImpExistsImp (aux3 (X := fun i _ => Fin (n i + 1)) fun i => allEq (S i)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨_, fun k => S (e k), fun k => n (e k)⟩,
    ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e) fun x => ?_⟩
  rw [aux3, ← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rfl

protected theorem aux3 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, ExistsFinImpExistsImp (T i)) : ExistsFinImpExistsImp (aux3 T) := by
  choose z hz using h
  refine ExistsFinImpExistsImp.congr ?_ ⟨ExistsImpEqGtDef.aux3 fun i => (hz i).1, ExistsImpEqGtDef.aux3 fun i => (hz i).2⟩
  refine (eqFinEqFinOne (fun p : Σ i, Fin (z i).m => (z p.1).S p.2) fun p => (z p.1).n p.2).congr
    (ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => Equiv.piCurry fun i j => Fin ((z i).n j + 1)) fun x => ?_)
  rw [aux3, Fintype.prod_sigma]
  rfl

protected theorem powerOf (h : ExistsFinImpExistsImp T) (n : ℕ) : ExistsFinImpExistsImp (powerOf n T) := ExistsFinImpExistsImp.aux3 (X := fun _ : Fin n => Y) fun _ => h

protected theorem tensorProd (hS : ExistsFinImpExistsImp S) (hT : ExistsFinImpExistsImp T) : ExistsFinImpExistsImp (tensorProd S T) := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨w, hw⟩ := hT
  refine ExistsFinImpExistsImp.congr ?_ ⟨hz.1.tensorProd hw.1, hz.2.tensorProd hw.2⟩
  exact (ExistsFinImpExistsImp.aux3 fun b : Bool => fn161 (cond b z w)).congr
    ⟨ExistsImpEqGtDef.sub' (fun _ x => (x true, x false)) fun x => Fintype.prod_bool _,
      ExistsImpEqGtDef.sub' (fun _ x b => match b with | true => x.1 | false => x.2) fun x => by
        rw [CoreLib.aux3, Fintype.prod_bool]
        rfl⟩

protected theorem allEq {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    ExistsFinImpExistsImp (allEq (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine ExistsFinImpExistsImp.congr (S := allEq (A := Fin (n + 1)) S) ?_
    ⟨existsImp_allEq_eq_allEq S (by simp [hn]), existsImp_allEq_eq_allEq S (by simp [hn])⟩
  exact ⟨⟨1, fun _ => S, fun _ => n⟩, existsImp_powerOf_one _⟩

end ExistsFinImpExistsImp
end CoreLib.Networks
