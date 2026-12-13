import Latticeinterval

/-! Three independent paired depth-three walls force an actual lattice
decomposition in dimension four; this includes rank four. -/
noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}


variable [Fintype I]

namespace Walls.Diagonal
variable {W U T : S.Walls z} {P : W.Pole U T} (A : Diagonal P)

def plane (hd : ∀ i, 3 ≤ S.D z i) : Oda.Diagonal.Press I where
  d := S.D z
  a := A.a
  b i := S.row i P.k
  depth := hd
  parity i := by
    refine ⟨S.height i - S.row i A.w,?_⟩
    simp only [D,a,d,map_add,map_sub];ring
  unit := P.units
  flat _ hi := A.vertical hi
  pos := ⟨P.r,P.val⟩
  joint t w hv i j hi h₁ h₂ := by
    let y := t • embed A.d + w • embed P.k
    have hf (r) : S.normal r y = t*A.a r+w*(S.row r P.k:ℝ) := by
      simp only [normal,y,map_add,map_smul,smul_eq_mul,extend_at,a]
    obtain ⟨v,h₃,h₄⟩ := S.on_ridge (z:=z) (y:=y) (i:=i) (j:=j)
      (fun r => (hf r).trans_le (hv r)) ((hf i).trans h₁) ((hf j).trans h₂)
    exact A.corner hi h₃ h₄

include A in
theorem shift_split (hd : ∀ i, 3 ≤ S.D z i) : Split V z := by
  obtain ⟨l,hl⟩ := (A.plane hd).shift
  let x := A.w + l • P.k
  have ht (j) : S.row j x ≤ S.height j ∧ S.row j (z-x) ≤ S.height j := by
    have h : -S.D z j ≤ A.a j + 2*l*S.row j P.k ∧
        A.a j + 2*l*S.row j P.k ≤ S.D z j := hl j
    simp only [D,a,d,x,map_sub,map_add,map_zsmul] at h ⊢
    simp only [zsmul_eq_mul,Int.cast_id]
    rw [mul_assoc] at h
    omega
  have hs (y : L4) (hy : ∀ j, S.row j y ≤ S.height j) : Site V 1 y := by
    apply one_site.mpr
    apply (S.exact_hull _).mpr
    intro j
    change extend (S.row j) (embed y) ≤ (S.height j:ℝ)
    rw [extend_at]
    exact_mod_cast hy j
  exact ⟨x,z-x,hs _ (fun j => (ht j).1),hs _ (fun j => (ht j).2),by abel⟩

end Walls.Diagonal

variable (S)

def hasTriple (z : L4) : Prop := ∃ W U T : S.Walls z, W.onto3 U T

theorem triple_split (hd : ∀ i, 3 ≤ S.D z i) (h : S.hasTriple z) : Split V z := by
  obtain ⟨W,U,T,ho⟩ := h
  obtain ⟨P⟩ := W.pole U T ho
  obtain ⟨A⟩ := P.diagonal
  exact A.shift_split hd

def few : Prop :=
  ∀ z, Site V 2 z → (∀ i, 3 ≤ S.D z i) → (∃ i, S.D z i = 3) → ¬S.hasTriple z → Split V z

theorem idp_iff_few : IDP V ↔ (∀ i, (S.facet i).chart.mixed) ∧ S.few := by
  rw [S.idp_iff_two]
  constructor
  · exact fun h => ⟨h.1,fun x hx hd he _ => h.2 x hx hd he⟩
  intro h
  refine ⟨h.1,?_⟩
  intro x hx hd he
  by_cases ht : S.hasTriple x
  · exact S.triple_split hd ht
  exact h.2 x hx hd he ht

end Oda.Concrete.Smooth
