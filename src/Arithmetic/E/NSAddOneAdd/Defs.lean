import Arithmetic.FintypeCardLe

namespace Arithmetic2.E.NSAddOneAdd2

def powAddOneDivSub (b l : ℕ) : ℕ := 4 ^ ((l + b + 1) / 2) - 1

def addOneMulDefEq (N : ℕ) : ℕ := (N + 1) * N

def addOnePowDef (S N : ℕ) : ℕ := addOneMulDefEq^[S] N

def defDefAddEq : ℕ := 6

def defAddOneEq : ℕ := 22

def addOneAddMulDef : ℕ := defDefAddEq + 1 + 2 * defAddOneEq

def eq36 : ℕ := addOneAddMulDef + 3

def fn81 (l : ℕ) : ℕ := powAddOneDivSub defDefAddEq l

end Arithmetic2.E.NSAddOneAdd2
