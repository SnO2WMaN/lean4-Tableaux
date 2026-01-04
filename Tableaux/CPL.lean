import Mathlib.Data.List.Basic
import Mathlib.Order.Lattice

namespace CPL

inductive Formula : Type
| atom  : ℕ → Formula
| natom : ℕ → Formula
| and   : Formula → Formula → Formula
| or    : Formula → Formula → Formula
deriving DecidableEq

namespace Formula


prefix:90 "♯" => Formula.atom
prefix:90 "♭" => Formula.natom
infixl:84 " ⋏ " => Formula.and
infixl:83 " ⋎ " => Formula.or

abbrev bot : Formula := ♯0 ⋏ ♭0
notation:max "⊥" => Formula.bot

abbrev top : Formula := ♯0 ⋎ ♭0
notation:max "⊤" => Formula.top

def neg : Formula → Formula
| ♯n => ♭n
| ♭n => ♯n
| φ ⋏ ψ => (φ.neg) ⋎ (ψ.neg)
| φ ⋎ ψ => (φ.neg) ⋏ (ψ.neg)
prefix:90 "∼" => Formula.neg

abbrev imp (φ ψ : Formula) : Formula := ∼φ ⋎ ψ
infixr:85 " ➝ " => imp

@[grind]
def weight : Formula → ℕ
| ♯_ => 0
| ♭_ => 0
| φ ⋏ ψ => φ.weight + ψ.weight + 1
| φ ⋎ ψ => φ.weight + ψ.weight + 1

variable {φ ψ : Formula}

def toStr : Formula → String
| ♯n => s!"♯{n}"
| ♭n => s!"♭{n}"
| φ ⋏ ψ => s!"({toStr φ} ⋏ {toStr ψ})"
| φ ⋎ ψ => s!"({toStr φ} ⋎ {toStr ψ})"

instance : Repr (Formula) := ⟨fun t _ => toStr t⟩
instance : ToString (Formula) := ⟨toStr⟩

end Formula


abbrev Branch := List Formula

namespace Branch

variable {φ ψ : Formula} {Γ : Branch}

def Closed (Γ : Branch) : Bool := ∃ φ : Formula, φ ∈ Γ ∧ ∼φ ∈ Γ
abbrev Opened (Γ : Branch) : Bool := !Γ.Closed

#eval Branch.Closed [♯0, ♭0]


@[grind] def weight (Γ : Branch) : ℕ := Γ.foldr (λ φ a => φ.weight + a) 0

@[grind =] lemma weight_nil : Branch.weight [] = 0 := by simp [Branch.weight];
@[grind .] lemma weight_cons : Branch.weight Γ ≤ Branch.weight (φ :: Γ) := by simp [Branch.weight];

lemma weight_and : weight (φ :: Γ) < weight ((φ ⋏ ψ) :: Γ) := by induction Γ <;> grind;
lemma weight_or₁ : weight (φ :: Γ) < weight ((φ ⋎ ψ) :: Γ) := by induction Γ <;> grind;
lemma weight_or₂ : weight (ψ :: Γ) < weight ((φ ⋎ ψ) :: Γ) := by induction Γ <;> grind;
attribute [simp, grind .] weight_and weight_or₁ weight_or₂

end Branch


abbrev Tree := List Branch

namespace Tree

def Closed (T : Tree) : Bool := ∀ Γ ∈ T, Γ.Closed

def closedBranches (T : Tree) : List Branch := T.filter Branch.Closed
def closedBranch (T : Tree) := T.closedBranches.head?

def openBranches (T : Tree) : List Branch := T.filter Branch.Opened
def openBranch (T : Tree) := T.openBranches.head?

end Tree


@[grind]
def Branch.expand : Branch → Tree
| [] => [[]]
| ♯a :: Γ => (expand Γ).map (insert (♯a))
| ♭a :: Γ => (expand Γ).map (insert (♭a))
| (φ ⋏ ψ) :: Γ => (expand (φ :: ψ :: Γ)).map (insert (φ ⋏ ψ))
| (φ ⋎ ψ) :: Γ =>
  letI Γφ := expand (φ :: Γ)
  letI Γψ := expand (ψ :: Γ)
  (Γφ ++ Γψ) |>.map (insert (φ ⋎ ψ))
termination_by b => (b.weight, b.length)
decreasing_by all_goals grind;

#eval Branch.expand [∼((♯0 ⋏ ♯1) ➝ ♯0)]
#eval Branch.expand [∼((♯0 ⋏ ♯1) ➝ ♯1)]
#eval Branch.expand [∼(♯0 ➝ (♯0 ⋎ ♯1))]
#eval Branch.expand [∼(♯1 ➝ (♯0 ⋏ ♯1))]
#eval Branch.expand [∼((♯0 ➝ ♯1) ➝ (♯1 ➝ ♯2) ➝ (♯0 ⋎ ♯1) ➝ ♯2)]
#eval Branch.expand [∼(⊥ ➝ ♯2)]
#eval Branch.expand [∼⊤]
#eval Branch.expand [∼(♯0 ➝ ♯1 ➝ ♯0)]
#eval Branch.expand [∼((♯1 ⋏ ♯2) ➝ ⊤)]

def Deducible (Γ : List Formula) (φ : Formula) : Bool := Branch.expand ((∼φ) :: Γ) |>.Closed
infix:50 " ⊢ₜ " => Deducible

#eval [] ⊢ₜ (♯0 ⋏ ♯1) ➝ ♯0
#eval [] ⊢ₜ (♯0 ⋏ ♯1) ➝ ♯1
#eval [] ⊢ₜ ♯0 ➝ (♯0 ⋎ ♯1)
#eval [] ⊢ₜ ♯1 ➝ (♯0 ⋎ ♯1)
#eval [] ⊢ₜ (♯0 ➝ ♯1) ➝ (♯1 ➝ ♯2) ➝ (♯0 ⋎ ♯1) ➝ ♯2
#eval [] ⊢ₜ ♯0 ➝ ♯1 ➝ ♯0
#eval [] ⊢ₜ (♯0 ➝ ♯1 ➝ ♯2) ➝ (♯0 ➝ ♯1) ➝ (♯0 ➝ ♯2)
#eval [] ⊢ₜ ⊥ ➝ (♯0 ⋏ ♯1)
#eval [] ⊢ₜ (♯1 ⋏ ♯2) ➝ ⊤
#eval [♯0, ♯0 ➝ ♯1] ⊢ₜ ♯1
#eval [] ⊢ₜ (♯0 ⋎ ♯1)

example : ([♯0, ♯0 ➝ ♯1] ⊢ₜ ♯1)  := by native_decide
example : ([] ⊢ₜ (♯0 ⋏ ♯1) ➝ ♯0) := by native_decide
example : ([♯0, ♯0 ➝ ♯1] ⊢ₜ ♯1)  := by native_decide
example : ([♯0, ♯0 ➝ ♯1] ⊢ₜ ♯1)  := by native_decide

structure Display where
  Γ : List Formula
  φ : Formula
def Display.deducible (D : Display) : Bool := D.Γ ⊢ₜ D.φ
def Display.tree (D : Display) : Tree := Branch.expand ((∼D.φ) :: D.Γ)

#eval
  let D : Display := ⟨[(♯0 ➝ (♯5 ⋎ ♯6)), (♯1 ➝ (♯5 ⋎ ♯6)), (♯0 ⋎ ♯1), ♯5 ➝ ♯2, ♯6 ➝ ♯2], ♯3⟩
  D.tree.openBranch

end CPL
