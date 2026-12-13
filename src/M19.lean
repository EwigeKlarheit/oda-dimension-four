import M18

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

def Reaches (S:Smooth V I) (z:L4) (i:I) (c:Bool) (n:L4→+ℤ) (x:L4) :=
  ∀p,S.Zone z i c p→extend n p≤n x

omit [Fintype I] in
theorem Reaches.add (H:S.Reaches z i c n x) {r:L4→+ℤ} (G:S.Legal z i c r (r x))
    (m:ℤ) (hm:0≤m) : S.Legal z i c (r+m • n) ((r+m • n) x):=by
  intro p hp
  simp only [map_add,map_zsmul,LinearMap.add_apply,LinearMap.smul_apply,
    AddMonoidHom.add_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id,Int.cast_add,Int.cast_mul]
  exact add_lt_add_of_lt_of_le (G p hp)
    (mul_le_mul_of_nonneg_left (H p hp) (by exact_mod_cast hm))

theorem Outside.crown (R:S.Outside z i) {p:R4} (hp:S.Zone z i c p) (n:L4→+ℤ):
    ∃x:L4,S.Zone z i c (embed x) ∧ extend n p≤n x :=by
  obtain ⟨hi,hp⟩:=hp
  cases c
  · change p∈hull V at hp
    obtain ⟨v,hv,he⟩:=S.rear_emit i (extend n) (p:=p) (fun j _=>(S.val_hull p).mp hp j)
    rw [hi,zero_mul,add_zero,extend_at] at he
    exact ⟨v,⟨by rw [val_int,show S.sl i v=0 from hv,Int.cast_zero],vertex v⟩,he⟩
  change embed z-p∈hull V at hp
  have ht:S.val (embed z-p) i=1:=by
    have he:=S.pack_int i z
    rw [R.one,Int.cast_one] at he
    unfold val at hi ⊢;unfold pack at he
    rw [map_sub];linarith only [he,hi]
  obtain ⟨v,hv,he⟩:=S.rear_emit i (-extend n) (p:=embed z-p)
    (fun j _=>(S.val_hull _).mp hp j)
  rw [ht,one_mul,LinearMap.neg_apply,LinearMap.neg_apply,LinearMap.neg_apply,map_sub,
    extend_at,extend_at,extend_at] at he
  refine ⟨z-S.firstSite v i,⟨?_,?_⟩,?_⟩
  · rw [val_int,sl_sub,R.one,S.first_main hv];norm_num
  · change embed z-embed (z-S.firstSite v i)∈hull V
    rw [map_sub,sub_sub_cancel];exact one_site.mp (S.unit_site v i)
  rw [map_sub,firstSite,map_add];push_cast;linarith only [he]

end Oda.Concrete.Smooth

