import H26

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable (W U : S.Walls z)

theorem integral_ext {R : S.Ridge} (h : W.frame U R) {x y : L4}
    (ha : W.p x = W.p y) (hb : U.p x = U.p y)
    (hc : S.row R.a x = S.row R.a y) (hd : S.row R.b x = S.row R.b y) : x = y := by
  apply Oda.Assembly.embed_inj
  exact W.determine U h (x:=embed x) (y:=embed y) (by rw [at_vec,at_vec,ha]) (by rw [at_vec,at_vec,hb])
    (by rw [normal,extend_at,extend_at,hc]) (by rw [normal,extend_at,extend_at,hd])

theorem hit_proj {a x : L4} :
    embed x - embed a ∈ W.vert U ↔ W.p x = W.p a ∧ U.p x = U.p a := by
  simp [on_vert,at_vec,sub_eq_zero]

def mark (k : ℤ) := decide (k%2=0)

theorem half_mark {s t : ℤ} (h : mark s = mark t) : (s+t)/2+(s+t)/2 = s+t := by
  simp [mark] at h;omega

variable [Fintype I]

theorem deck_exists (h : W.pair U) (a : L4) : ∃ P : Pad, P.axis = W.vert U ∧ P.a = a := by
  letI : Nonempty V := Finset.nonempty_coe_sort.mpr S.nonempty
  obtain ⟨R,hR⟩ := W.pick U h (Classical.arbitrary V)
  let F := S.row R.a
  let G := S.row R.b
  refine ⟨⟨W.vert U,a,fun x => (mark (F x),mark (G x)),?_,W.thin U h⟩,rfl,rfl⟩
  intro x y hx hy he
  rw [hit_proj] at hx hy
  obtain ⟨m,ha,hb,hc,hd⟩ := W.grid U hR (W.p a) (U.p a) ((F x+F y)/2) ((G x+G y)/2)
  refine ⟨m,W.integral_ext U hR (by rw [map_add,map_add,hx.1,hy.1,ha])
    (by rw [map_add,map_add,hx.2,hy.2,hb]) ?_ ?_⟩
  · rw [map_add,map_add,hc];exact half_mark (congrArg Prod.fst he)
  rw [map_add,map_add,hd];exact half_mark (congrArg Prod.snd he)

def deck (h : W.pair U) (a : L4) : Pad := (W.deck_exists U h a).choose

theorem deck_axis (h : W.pair U) (a : L4) : (W.deck U h a).axis = W.vert U :=
  (W.deck_exists U h a).choose_spec.1

theorem deck_base (h : W.pair U) (a : L4) : (W.deck U h a).a = a :=
  (W.deck_exists U h a).choose_spec.2

theorem deck_site (h : W.pair U) (a x : L4) :
    (W.deck U h a).site x ↔ W.p x = W.p a ∧ U.p x = U.p a := by
  rw [Pad.site,Pad.on,deck_base,deck_axis,hit_proj]

theorem deck_on (h : W.pair U) (a : L4) (x : R4) :
    (W.deck U h a).on x ↔ W.f x = (W.p a:ℝ) ∧ U.f x = (U.p a:ℝ) := by
  simp [Pad.on,deck_base,deck_axis,on_vert,at_vec,sub_eq_zero]

theorem deck_room (h : W.pair U) (a : L4) : (W.deck U h a).room := by
  intro X
  rw [deck_axis]
  exact W.space U (extend X.n)

end Oda.Concrete.Smooth.Walls

