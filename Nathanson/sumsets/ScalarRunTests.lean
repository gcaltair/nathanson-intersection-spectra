import ScalarRunSupports

/-!
# Executable tests for a single choice of the failed sums

Question 2 takes the pointwise intersection over all minimal supports.
Question 6 instead requires one support which works at all tested orders.
The free test ignores the scalar generators.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar.Run
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G]
  {C D E : Finset G} {Y : Finset Nat} {w : Nat → G} {e n h : Nat} {x : G}
  {S : Finset (Finset G)} {T : Nat → Finset G} {R : Nat → Set G}

/-- Pointwise intersection of a nonempty family of tables. The empty
case is assigned an arbitrary value and is unreachable for valid inputs. -/
def meet (S : Finset (Finset G)) (f : Finset G → Nat → Finset G) :=
  if p : S.Nonempty then S.inf' p f else fun _ => ∅

omit [AddCommGroup G] in
theorem mem_meet (f : Finset G → Nat → Finset G) (p : S.Nonempty) :
    x∈meet S f h ↔ ∀ D∈S, x∈f D h := by
  rw [meet,dite_eq_left p,Finset.inf'_apply,Finset.mem_inf' p]

def forced (E : Finset G) (e : Nat) (U : Nat → Finset G) (n : Nat) :=
  meet (pool E e U n) (fun D => table e U D n)

omit [DecidableEq G] in
theorem seeds_zero (x : G) (u : x∈seeds C Y w 0) : x=0 := by
  simp [seeds,Active] at u

theorem seed_row (o : 1∈Y) (t : (D:Set G)⊆multiples G e) (i : h≤n) :
    view (table e (seeds C Y w) D n) h = Rows e (Seed C Y w) D h := by
  rw [table_spec seeds_zero t i,view_seeds o]

theorem forced_spec (q : (E:Set G)=multiples G e) (o : 1∈Y) (l : (Y:Set Nat)⊆upto n)
    (i : h≤n) : view (forced E e (seeds C Y w) n) h = Forced e (Seed C Y w) h := by
  obtain ⟨D,b,_⟩ := fits_refine q o l (maximal e (seed_input (w:=w) C.finite_toSet))
  ext y
  rw [view,Finset.mem_coe,forced,mem_meet _ ⟨D,b⟩]
  constructor
  · intro a A t
    obtain ⟨B,u,d⟩ := fits_refine q o l t
    apply Gen.enlarge _ d
    change y∈Rows e (Seed C Y w) B h
    rw [←seed_row o (pool_fits q o l u).1 i]
    exact a _ u
  intro a B u
  have t := pool_fits q o l u
  change y∈view (table e (seeds C Y w) B n) h
  rw [seed_row o t.1 i]
  exact a B t

def clean (C : Finset G) (Y : Finset Nat) (T : Nat → Finset G) :=
  decide (∀ h∈Y, T h ⊆ sums C h)

theorem clean_spec (r : ∀ h∈Y, view T h=R h) :
    clean C Y T = true ↔ Clean C Y R := by
  rw [clean,decide_eq_true_eq]
  constructor
  · intro t h u x a
    rw [←r h u] at a
    exact mem_sums.mp (t h u a)
  intro t h u x a
  apply mem_sums.mpr
  apply t h u
  rw [←r h u]
  exact a

theorem clean_table (o : 1∈Y) (l : (Y:Set Nat)⊆upto n) (t : (D:Set G)⊆multiples G e) :
    clean C Y (table e (seeds C Y w) D n) = true ↔ Clean C Y (Rows e (Seed C Y w) D) :=
  clean_spec (fun _ u => seed_row o t (l u))

def checkIndex (C E : Finset G) (e n : Nat) (Y : Finset Nat) (U : Nat → Finset G) :=
  clean C Y (forced E e U n)

theorem checkIndex_spec (q : (E:Set G)=multiples G e) (o : 1∈Y) (l : (Y:Set Nat)⊆upto n) :
    checkIndex C E e n Y (seeds C Y w) = true ↔ Clean C Y (Forced e (Seed C Y w)) :=
  clean_spec (fun _ u => forced_spec q o l (l u))

def checkChain (C E : Finset G) (e n : Nat) (Y : Finset Nat) (U : Nat → Finset G) :=
  someTrue (pool E e U n) (fun D => clean C Y (table e U D n))

theorem checkChain_spec (q : (E:Set G)=multiples G e) (s : 0∈C)
    (o : 1∈Y) (l : (Y:Set Nat)⊆upto n) :
    checkChain C E e n Y (seeds C Y w) = true ↔
    ∃ D : Set G, D.Nonempty ∧ Fits e (Seed C Y w) D ∧ Clean C Y (Rows e (Seed C Y w) D) := by
  rw [checkChain,someTrue,decide_eq_true_eq]
  constructor
  · rintro ⟨D,u,a⟩
    have t := pool_fits q o l u
    exact ⟨D,⟨_,sum_one.mp (t.2 _ _ (seed_first o s))⟩,t,(clean_table o l t.1).mp a⟩
  rintro ⟨A,_,t,c⟩
  obtain ⟨D,u,d⟩ := fits_refine q o l t
  refine ⟨D,u,(clean_table o l (pool_fits q o l u).1).mpr ?_⟩
  exact fun h j _ r => c h j (Gen.enlarge r d)

def checkFree (C : Finset G) (n : Nat) (Y : Finset Nat) (U : Nat → Finset G) :=
  clean C Y (table 0 U ∅ n)

theorem checkFree_spec (o : 1∈Y) (l : (Y:Set Nat)⊆upto n) :
    checkFree C n Y (seeds C Y w) = true ↔ Clean C Y (Rows 0 (Seed C Y w) ∅) := by
  simpa only [checkFree,Finset.coe_empty] using
    (clean_table (C:=C) (D:=∅) (w:=w) (e:=0) o l (by simp))

#print axioms forced_spec
#print axioms checkIndex_spec
#print axioms checkChain_spec
#print axioms checkFree_spec
end AbelianSpectra.Scalar.Run
