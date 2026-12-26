module

public import MapEquation.Relative

/-! The 16 binary constraints in Sorkin's gadget as used by Håstad.
A right vertex agrees with the diagonally opposite left vertex and
disagrees with its other three neighbours. -/
namespace MapEquation.Cube

def hit (x y : Bool) : Nat := if x = y then 1 else 0

def column (a b c d y : Bool) : Nat :=
  hit a y + hit (!b) y + hit (!c) y + hit (!d) y

def best (a b c d : Bool) := max (column a b c d false) (column a b c d true)

def earn (a b c d u v w z : Bool) :=
  column a b c d u + column b a c d v + column c a b d w + column d a b c z

def target (a b c d : Bool) : Nat := if ((a ^^ b) ^^ c) = d then 12 else 10

theorem opt_table : ∀ a b c d : Bool,
    best a b c d + best b a c d + best c a b d + best d a b c = target a b c d := by
  decide

theorem exact_gadget (a b c d : Bool) :
    (∀ u v w z, earn a b c d u v w z ≤ target a b c d) ∧
    ∃ u v w z, earn a b c d u v w z = target a b c d := by
  have upper (i j k l y : Bool) : column i j k l y ≤ best i j k l := by
    cases y
    · exact le_max_left _ _
    · exact le_max_right _ _
  have attain (i j k l : Bool) : ∃ y, column i j k l y = best i j k l := by
    rcases le_total (column i j k l false) (column i j k l true) with h|h
    · exact ⟨true, (max_eq_right h).symm⟩
    · exact ⟨false, (max_eq_left h).symm⟩
  rw [← opt_table]
  constructor
  · intro u v w z
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (upper _ _ _ _ u)
      (upper _ _ _ _ v)) (upper _ _ _ _ w)) (upper _ _ _ _ z)
  obtain ⟨u,hu⟩ := attain a b c d
  obtain ⟨v,hv⟩ := attain b a c d
  obtain ⟨w,hw⟩ := attain c a b d
  obtain ⟨z,hz⟩ := attain d a b c
  exact ⟨u,v,w,z, by rw [earn, hu,hv,hw,hz]⟩

end MapEquation.Cube
