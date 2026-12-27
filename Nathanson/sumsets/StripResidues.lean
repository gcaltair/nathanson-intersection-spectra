import StripSetup

/-!
# Excluding collisions between two lists of partial sums

All inequalities involve only heights. Equal colors mean the
difference of the two group elements is a multiple of the endpoint.
-/
set_option autoImplicit false
namespace AbelianSpectra.Strip
universe u v
variable {G : Type u} [AddCommGroup G] {C : Set G} {a x y z : G}
  {i j k L t q r : Nat} {U V : List G} {H : G →+ Int} {F : Type v} {R : G → F}

theorem height_of (p : x = y + q • a) (H : G →+ Int) : H x = H y + (q:Int)*H a := by
  rw [p,map_add,map_nsmul,nsmul_eq_mul]

theorem below_one (b : Band C a H) (s : H x < H y + H a)
    (f : x=y+q • a) : x=y := by
  have eq := height_of f H
  have le : (q:Int)*H a < 1*H a := by linarith
  have q0 := Int.lt_of_mul_lt_mul_right le b.pos.le
  rw [show q=0 by omega,zero_nsmul,add_zero] at f
  exact f

theorem color_inj (b : Band C a H) (ρ : Residues a H R)
    (s : H x < H y+H a) (w : H y < H x+H a) (e : R x = R y) : x=y := by
  rcases le_total (H y) (H x) with h|h
  · obtain ⟨q,f⟩ := ρ _ _ e h
    exact below_one b s f
  obtain ⟨q,f⟩ := ρ _ _ e.symm h
  exact (below_one b w f).symm

theorem diff_multiple (p : Band C a H) (ρ : Residues a H R)
    (le : i≤j) (d : ∃ z ∈ Sums C (j-i), y=x+z)
    (e : R y = R x) : ∃ q : Nat, q+i ≤ j ∧ y = x+q • a := by
  obtain ⟨z,v,rfl⟩ := d
  have b := p.nonneg v
  obtain ⟨q,h⟩ := ρ _ _ e (by rw [map_add]; omega)
  have w := add_left_cancel h
  have f := high_sum p.high v
  rw [w,map_nsmul,nsmul_eq_mul] at f
  have := Int.le_of_mul_le_mul_right f p.pos
  exact ⟨q,by omega,h⟩

variable (o : Opt C a H x L U V t)
include o

theorem Opt.pre_ne (ρ : Residues a H R) (l : j≤U.length) (n : i<j) :
    R (part U j) ≠ R (part U i) := by
  intro s
  obtain ⟨q,b,f⟩ := diff_multiple o.p ρ n.le (part_diff o.pre n.le l) s
  have := o.pre_replace l (o.pre_in (i:=i) (by omega)) f (by omega)
  omega

theorem Opt.post_ne (ρ : Residues a H R) (l : j≤V.length) (n : i<j) :
    R (part V j) ≠ R (part V i) := by
  intro s
  obtain ⟨q,b,f⟩ := diff_multiple o.p ρ n.le (part_diff o.post n.le l) s
  have := (o.post_replace l (o.post_in (i:=i) (by omega)) f (by have := o.limit; omega)).2
  omega

theorem Opt.pre_not_low (ρ : Residues a H R) (l : i≤U.length) (n : 2≤i)
    {c : G} (m : c ∈ C) (w : H c < H a) : R (part U i) ≠ R c := by
  intro s
  have y := o.p.nonneg (o.pre_in l)
  have le : H c ≤ H (part U i) := by
    by_contra h
    obtain ⟨q,f⟩ := ρ _ _ s.symm (le_of_not_ge h)
    exact h (le_of_eq (congrArg H (below_one o.p (by omega) f)))
  obtain ⟨q,f⟩ := ρ _ _ s le
  have b := o.pre_strict l (by omega)
  have y₁ := o.p.low c m
  have g := height_of f H
  have u := Int.lt_of_mul_lt_mul_right (a:=H a) (b:=(q:Int)) (c:=(i:Int))
    (by linarith) o.p.pos.le
  have := o.pre_replace l (sum_one.mpr m) f (by omega)
  omega

theorem Opt.post_not_high (ρ : Residues a H R) (l : i≤V.length) (n : 2≤i)
    {c : G} (m : c ∈ C) (w : 0 < H c) : R (part V i) ≠ R c := by
  intro s
  have y := o.post_pos l (by omega)
  have y₁ := o.p.high c m
  have le : H c ≤ H (part V i) := by
    by_contra h
    obtain ⟨q,f⟩ := ρ _ _ s.symm (le_of_not_ge h)
    exact h (le_of_eq (congrArg H (below_one o.p (by omega) f)))
  obtain ⟨q,f⟩ := ρ _ _ s le
  have b := high_sum o.p.high (o.post_in l)
  have g := height_of f H
  have u := Int.lt_of_mul_lt_mul_right (a:=H a) (b:=(q:Int)) (c:=(i:Int))
    (by linarith) o.p.pos.le
  have := (o.post_replace l (sum_one.mpr m) f (by have := o.limit; omega)).2
  omega

theorem Opt.post_not_low (ρ : Residues a H R) (s₀ : V.length<L)
    (l : i≤V.length) (n : 2≤i ∨ H (part V i)=H a)
    {c : G} (m : c ∈ C) (w : H c < H a) : R (part V i) ≠ R c := by
  intro s
  have y := o.p.nonneg (o.post_in l)
  have le : H c ≤ H (part V i) := by
    by_contra h
    obtain ⟨q,f⟩ := ρ _ _ s.symm (le_of_not_ge h)
    exact h (le_of_eq (congrArg H (below_one o.p (by omega) f)))
  obtain ⟨q,f⟩ := ρ _ _ s le
  have b := high_sum o.p.high (o.post_in l)
  have y₁ := o.p.low c m
  have g := height_of f H
  have u := Int.le_of_mul_le_mul_right (a:=H a) (b:=(q:Int)) (c:=(i:Int))
    (by linarith) o.p.pos
  obtain ⟨rfl,d⟩ := o.post_replace l (sum_one.mpr m) f (by omega)
  simp only [Nat.cast_zero,zero_mul,add_zero] at g
  omega

/-- If the left prefix has greater height, the order of averages forces
a strict saving in length. -/
theorem Opt.save (l : i≤U.length) (m : j≤V.length) (n : 0<j)
    (e : part U i=part V j+q • a) : j+q<i := by
  by_contra h
  have b := o.pre_slope l
  have c := o.post_slope m
  have w := height_of e H
  rw [w] at b
  have p := o.p.nonneg o.g.fst
  have g := Int.mul_le_mul_of_nonneg_right
    (show (i:Int)≤(j:Int)+q by omega) p
  have s := Int.mul_le_mul_of_nonneg_left (o.g.top o.p).le (Int.natCast_nonneg q)
  have d := Int.mul_pos (show (0:Int)<j by omega) o.p.pos
  linarith

theorem Opt.cross_ne (ρ : Residues a H R) (l : i≤U.length) (m : j≤V.length) (n : 0<j)
    (b : H (part V j)<((t:Int)+1)*H a) :
    R (part U i) ≠ R (part V j) := by
  intro s
  rcases le_or_gt (H (part V j)) (H (part U i)) with low|high
  · obtain ⟨q,e⟩ := ρ _ _ s low
    have w := o.save l m n e
    have := o.pre_replace l (o.post_in m) e w.le
    omega
  obtain ⟨q,e⟩ := ρ _ _ s.symm high.le
  have q₀ : q ≠ 0 := by
    rintro rfl
    rw [zero_nsmul,add_zero] at e
    exact (ne_of_gt high) (congrArg H e)
  have y := o.p.nonneg (o.pre_in l)
  have u := height_of e H
  have t₀ : (q:Int)*H a < ((t:Int)+1)*H a := by omega
  have t₁ := Int.lt_of_mul_lt_mul_right t₀ o.p.pos.le
  have le := o.pre_exchange l (o.post_in m) e (by omega)
  exact q₀ (o.post_replace m (o.pre_in l) e (by have := o.limit; omega)).1

end AbelianSpectra.Strip
