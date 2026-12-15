import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.ProblemWell
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.ProblemZero
import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.ProblemZero2
import Arithmetic.ExplicitBounds.ZeroLeMapSum

noncomputable section

namespace ExplicitBounds2.NSNumAtomsFoldr
open CoreLib Arithmetic2
open CoreLib.JetTheory (Term ZeroZero2)
open CoreLib.JetTheory.TransferProp (numAtoms)

section CMFieldProperties

variable {α β : Type}

private theorem map_eq_map6 (g : α → β) (x y : Term α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

private theorem map_eq_map8 (g : α → β) (x y : Term α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

private theorem atom_map_eq_atom (g : α → β) (a : α) : (Term.atom a).map g = Term.atom (g a) := rfl

private theorem foldrInf_map_eq_foldrInf (g : α → β) (x₀ : Term α) (l : List (Term α)) :
    (Term.foldrInfSection x₀ l).map g = Term.foldrInfSection (x₀.map g) (l.map (Term.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (Term.inf (y.map g)) ih

private theorem foldrSup_map_eq_foldrSup (g : α → β) (x₀ : Term α) (l : List (Term α)) :
    (Term.foldrSupDef x₀ l).map g = Term.foldrSupDef (x₀.map g) (l.map (Term.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (Term.sup (y.map g)) ih

private theorem aux_map_eq_aux {γ : Type} (g : α → Term β) (h : β → γ) (x : Term α) :
    (x.aux35 g).map h = x.aux35 fun a => (g a).map h :=
  Term.aux_eq_aux_eq _ _ _

end CMFieldProperties

section ZeroZero2

variable {ι : Type} {dep : ι → ℕ} (s : ZeroZero2) {V V' : Type} [Zero V] [Zero V'] (f : V → V')
  (hf : f 0 = 0)
include hf

private theorem map_eq_zero_structImp (a : G.StructImpGeZero dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.StructImpGeZero dep V') := by
  unfold G.StructImpGeZero.map
  rw [ha, hf]

variable [Fintype ι] [DecidableEq ι]

private theorem dep_eq_map_eq :
    (G.ZeroZero2.M dep s (V := V)).map (G.StructImpGeZero.map f) = G.ZeroZero2.M dep s (V := V') := by
  have h6 : ∀ b, (G.ZeroZero2.atomDepAtom dep s b : Term (G.StructImpGeZero dep V)).map (G.StructImpGeZero.map f) =
      G.ZeroZero2.atomDepAtom dep s b := fun b =>
    congrArg₂ Term.inf (congrArg Term.atom (map_eq_zero_structImp f hf _ rfl))
      (congrArg Term.atom (map_eq_zero_structImp f hf _ rfl))
  unfold G.ZeroZero2.M
  generalize (Finset.univ : Finset (G.Struct4 dep)).toList = L
  cases L with
  | nil => exact congrArg Term.atom (map_eq_zero_structImp f hf _ rfl)
  | cons b l =>
    rw [foldrInf_map_eq_foldrInf, h6, List.map_map,
      show Term.map (G.StructImpGeZero.map f) ∘ G.ZeroZero2.atomDepAtom dep s = G.ZeroZero2.atomDepAtom dep s from funext h6]

private theorem alg_dep_eq_map :
    (G.ZeroZero2.Alg dep s (V := V)).map (G.StructImpGeZero.map f) = G.ZeroZero2.Alg dep s (V := V') := by
  unfold G.ZeroZero2.Alg
  rw [map_eq_map6, dep_eq_map_eq s f hf, foldrSup_map_eq_foldrSup, List.map_map, atom_map_eq_atom,
    map_eq_zero_structImp f hf _ rfl]
  congr 2
  exact List.map_congr_left fun b _ => congrArg Term.atom (map_eq_zero_structImp f hf _ rfl)

private theorem dep_absEq_map_eq {W : Type} (g : W → V) (a : Arithmetic2.Constraint ι W) :
    (G.ZeroZero2.S dep s (G.absEqGtAbsEq g a)).map (G.StructImpGeZero.map f) = G.ZeroZero2.S dep s (G.absEqGtAbsEq (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.absEqGtAbsEq, G.ZeroZero2.S]
    rw [map_eq_map8, map_eq_map6, dep_eq_map_eq s f hf, alg_dep_eq_map s f hf, atom_map_eq_atom]
    rfl
  | c ω γ =>
    simp only [G.absEqGtAbsEq, G.ZeroZero2.S]
    rw [map_eq_map8, map_eq_map6, dep_eq_map_eq s f hf, alg_dep_eq_map s f hf, atom_map_eq_atom,
      map_eq_zero_structImp f hf _ rfl]
    rfl

end ZeroZero2

theorem eqGt_eq_eqGt_map (T : Arithmetic2.Problem) (s : ZeroZero2) (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : ModP.ModPSystem p) (ζ : NSAbsFinEq.Struct71 W T.n) (σ : ℝ)
    (E : G.bool T.dep → ModP.Omega → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) (b : Bool) (x : Term (Arithmetic2.Constraint
        T.ι T.V)) :
    G.eqGtDep s ζ E σ y' x =
      ((eqGtDepAbsEqEq T s b x).map
        (G.StructImpGeZero.map
            fun v : BoolZeroEq T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval
        (G.absEqStepMul ζ E σ) := by
  unfold G.eqGtDep eqGtDepAbsEqEq
  rw [aux_map_eq_aux]
  refine congrArg (Term.eval _) (congrArg (fun F => Term.aux35 F x) (funext fun a => ?_))
  exact (dep_absEq_map_eq s (fun v : BoolZeroEq T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))
    (funext hy') (fun v => ((v, b) : BoolZeroEq T)) a).symm

theorem zMod_pow_eq_zero (T : Arithmetic2.Problem) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ)
    (e : T.V → T.ι → ℕ) (p : ℕ) (y' : T.V → T.ι → ℤ) (hT : T.WellFormed) (hV :
        Arithmetic2.E.ZeroEqZero T Q J q y e)
    (hy' : ∀ v, Arithmetic2.E.PowMulModEq q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) (l : T.ι) :
    ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0 := by
  have h := hy' T.o l
  rw [hV.zero, hV.small T.o hT.zero] at h
  simp only [Pi.zero_apply, pow_zero, one_mul] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact Int.modEq_zero_iff_dvd.1 h

private theorem problemZero4 : ProblemZeroZeroWellFormedImpMem :=
  impProblem problemZero problemZero3 problemZero2 problemWell2
    problemWell

private theorem Imp3.aux414 {T : Arithmetic2.Problem} {s : ZeroZero2} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : Imp3 T s m dp w ε) (h : WellFormedLeOne T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : ModP.ModPSystem p}
    (ζ : NSAbsFinEq.Struct71 W T.n) (σ : ℝ) (E : G.bool T.dep → ModP.Omega → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (m2 : L.MemAbsEvalValueSub T (flatMapEqGt T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : Term (Arithmetic2.Constraint T.ι T.V)) (h₁ : eqGtDepAbsEqEq T s b u ∈ flatMapEqGt T s)
    (h₂ : eqGtDepAbsEqEq T s b u ⊓ eqGtDepAbsEqEq T s b' u' ∈ flatMapEqGt T s) :
    |ModularVal.rel (L.evalValueDef T b u) (L.evalValueDef T b' u') -
        ModularVal.rel (G.eqGtDep s ζ E σ y' u) (G.eqGtDep s ζ E σ y' u')| ≤ 2 * (w * ε) := by
  have h6 : ∀ x ∈ flatMapEqGt T s, (numAtoms x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ((problemZero4 T s m h).1 x hx).2.trans hw)
      hε
  rw [eqGt_eq_eqGt_map T s p W ζ σ E y' hy' b u,
    eqGt_eq_eqGt_map T s p W ζ σ E y' hy' b' u', two_mul]
  exact aux357 _ _ _ _ _ _ ((m2 _ h₁).trans (h6 _ h₁)) ((m2 _ h₂).trans (h6 _ h₂))

theorem Imp3.aux308 {T : Arithmetic2.Problem} {s : ZeroZero2} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : Imp3 T s m dp w ε) (h : WellFormedLeOne T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) (p : ℕ) [Fact p.Prime] [NeZero p] (W : ModP.ModPSystem p)
    (ζ : NSAbsFinEq.Struct71 W T.n) (σ : ℝ) (E : G.bool T.dep → ModP.Omega → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (m2 : L.MemAbsEvalValueSub T (flatMapEqGt T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (r : Arithmetic2.Rule T.ι T.V) (hr : r ∈ T.rules) :
    |ModularVal.rel (L.evalValueDef T true r.S) (L.evalValueDef T false (r.K T.o)) -
        ModularVal.rel (G.eqGtDep s ζ E σ y' r.S) (G.eqGtDep s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε)
            ∧
      ∀ f ∈ r.pl, |ModularVal.rel (L.evalValueDef T true r.S) (L.evalValueDef T false f.P) -
          ModularVal.rel (G.eqGtDep s ζ E σ y' r.S) (G.eqGtDep s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
        |ModularVal.rel (L.evalValueDef T true r.S) (L.evalValueDef T true (.atom (.t r.z {f.ϖ} r.θ))) -
          ModularVal.rel (G.eqGtDep s ζ E σ y' r.S) (G.eqGtDep s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤
          2 * (w * ε) := by
  have hmem := (problemZero4 T s m h).2.2 r hr
  have key := L.aux414 h hε hw ζ σ E y' hy' m2
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end ExplicitBounds2.NSNumAtomsFoldr
