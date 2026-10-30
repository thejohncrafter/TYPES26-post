module TT.SyntacticLemmas.GenericLemma where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import OpsNotation  public
open import TT.Syntax    public
open import TT.Ops       public
open import TT.HEqLemmas public
open import TT.Telescope public
open import TT.OpsChain  public

record GenericLemmaInfo (LemmaData : (Γ : Ctx) → Set) : Set where
  field 
    lhs rhs : {Γ : Ctx} → LemmaData Γ → OpsChain Γ

    case-Γ-𝟙 : (Γ : Ctx) (dta : LemmaData Γ)
            → Γ [ lhs dta ] ≅ Γ [ rhs dta ]
    case-z-𝟙 : (Γ : Ctx) (A : Typ Γ) (dta : LemmaData (Γ , A))
            → z [ lhs dta ] ≅ z [ rhs dta ]
    case-s-𝟙 : (Γ : Ctx) (A : Typ Γ) (dta : LemmaData (Γ , A))
            → (v : Var Γ)
            → s v [ lhs dta ] ≅ s v [ rhs dta ]
    case-s-te : (Γ : Ctx) (dta : LemmaData Γ)
              → (Δ : Ctx) (A : Typ Δ) (v : Var Δ)
              → (te : Telescope Γ Δ)
              → Δ [ tele te (lhs dta) ] ≅ Δ [ tele te (rhs dta) ]
              → A [ tele te (lhs dta) ] ≅ A [ tele te (rhs dta) ]
              → v [ tele te (lhs dta) ] ≅ v [ tele te (rhs dta) ]
              → s v [ tele (te , A) (lhs dta) ] ≅ s v [ tele (te , A) (rhs dta) ]

open GenericLemmaInfo public

module MkGenericLemmas
  (LemmaData : (Γ : Ctx) → Set)
  (info : GenericLemmaInfo LemmaData)
  where

  generic-lemma-ctx
    : {Γ : Ctx} (dta : LemmaData Γ)
    → (Δ : Ctx)
    → (te : Telescope Γ Δ)
    → Δ [ tele te (info .lhs dta) ]
    ≅ Δ [ tele te (info .rhs dta) ]

  generic-lemma-var
    : {Γ : Ctx} (dta : LemmaData Γ)
    → {Δ : Ctx} (v : Var Δ)
    → (te : Telescope Γ Δ)
    → v [ tele te (info .lhs dta) ]
    ≅ v [ tele te (info .rhs dta) ]

  generic-lemma-typ
    : {Γ : Ctx} (dta : LemmaData Γ)
    → {Δ : Ctx} (A : Typ Δ)
    → (te : Telescope Γ Δ)
    → A [ tele te (info .lhs dta) ]
    ≅ A [ tele te (info .rhs dta) ]

  generic-lemma-trm
    : {Γ : Ctx} (dta : LemmaData Γ)
    → {Δ : Ctx} (t : Trm Δ)
    → (te : Telescope Γ Δ)
    → t [ tele te (info .lhs dta) ]
    ≅ t [ tele te (info .rhs dta) ]

  generic-lemma-var⊎trm
    : {Γ : Ctx} (dta : LemmaData Γ)
    → {Δ : Ctx} (x : Var Δ ⊎ Trm Δ)
    → (te : Telescope Γ Δ)
    → x [ tele te (info .lhs dta) ]
    ≅ x [ tele te (info .rhs dta) ]

  generic-lemma-ctx dta Γ 𝟙 =
    begin
      Γ [ tele 𝟙 (info .lhs dta) ]
    ≅⟨ ≅-ops-chain-ctx refl (tele-ops-chain-𝟙 (info .lhs dta)) ⟩
      Γ [ (info .lhs dta) ]
    ≅⟨ info .case-Γ-𝟙 Γ dta ⟩
      Γ [ (info .rhs dta) ]
    ≅⟨ ≅-ops-chain-ctx refl (tele-ops-chain-𝟙 (info .rhs dta)) ⟨
      Γ [ tele 𝟙 (info .rhs dta) ]
    ∎
  generic-lemma-ctx dta (Δ , A) (te , A) =
    cong-ops-chain-ctx-,
      te (info .lhs dta) te (info .rhs dta)
      (generic-lemma-ctx dta Δ te)
      (generic-lemma-typ dta A te)

  generic-lemma-var dta {Δ , A} z 𝟙 =
    begin
      z [ tele 𝟙 (info .lhs dta) ]
    ≅⟨ ≅-ops-chain-var refl refl (tele-ops-chain-𝟙 (info .lhs dta)) ⟩
      z [ (info .lhs dta) ]
    ≅⟨ info .case-z-𝟙 Δ A dta ⟩
      z [ (info .rhs dta) ]
    ≅⟨ ≅-ops-chain-var refl refl (tele-ops-chain-𝟙 (info .rhs dta)) ⟨
      z [ tele 𝟙 (info .rhs dta) ]
    ∎
  generic-lemma-var dta {Δ , A} (s v) 𝟙 =
    begin
      s v [ tele 𝟙 (info .lhs dta) ]
    ≅⟨ ≅-ops-chain-var refl refl (tele-ops-chain-𝟙 (info .lhs dta)) ⟩
      s v [ (info .lhs dta) ]
    ≅⟨ info .case-s-𝟙 Δ A dta v ⟩
      s v [ (info .rhs dta) ]
    ≅⟨ ≅-ops-chain-var refl refl (tele-ops-chain-𝟙 (info .rhs dta)) ⟨
      s v [ tele 𝟙 (info .rhs dta) ]
    ∎
  generic-lemma-var dta {Δ , A} z (te , A) =
    cong-ops-chain-var-z
      te (info .lhs dta) te (info .rhs dta)
      (generic-lemma-ctx dta Δ te)
      (generic-lemma-typ dta A te)
  generic-lemma-var dta {Δ , A} (s v) (te , A) =
    info .case-s-te _ dta Δ A v te
                    (generic-lemma-ctx dta Δ te)
                    (generic-lemma-typ dta A te)
                    (generic-lemma-var dta v te)

  generic-lemma-typ dta {Δ} (Π A F) te =
    cong-ops-chain-typ-Π
      te (info .lhs dta) te (info .rhs dta)
      (generic-lemma-ctx dta Δ te)
      (generic-lemma-typ dta A te)
      (generic-lemma-typ dta F (te , A))
  generic-lemma-typ dta {Δ} U te =
    cong-ops-chain-typ-U
      te (info .lhs dta) te (info .rhs dta)
      (generic-lemma-ctx dta Δ te)
  generic-lemma-typ dta {Δ} (E t) te =
    cong-ops-chain-typ-E
      te (info .lhs dta) te (info .rhs dta)
      (generic-lemma-ctx dta Δ te)
      (generic-lemma-trm dta t te)

  generic-lemma-trm dta {Δ} (` A v) te =
    cong-ops-chain-trm-`
      te (info .lhs dta) te (info .rhs dta)
      (generic-lemma-ctx dta Δ te)
      (generic-lemma-typ dta A te)
      (generic-lemma-var dta v te)
  generic-lemma-trm dta {Δ} (ƛ A F f) te =
    cong-ops-chain-trm-ƛ
      te (info .lhs dta) te (info .rhs dta)
      (generic-lemma-ctx dta Δ te)
      (generic-lemma-typ dta A te)
      (generic-lemma-typ dta F (te , A))
      (generic-lemma-trm dta f (te , A))
  generic-lemma-trm dta {Δ} (· A F f t) te =
    cong-ops-chain-trm-·
      te (info .lhs dta) te (info .rhs dta)
      (generic-lemma-ctx dta Δ te)
      (generic-lemma-typ dta A te)
      (generic-lemma-typ dta F (te , A))
      (generic-lemma-trm dta f te)
      (generic-lemma-trm dta t te)

  generic-lemma-var⊎trm dta {Δ} (inj₁ v) te =
    cong-ops-chain-var⊎trm-inj₁
      te (info .lhs dta) te (info .rhs dta)
      (generic-lemma-ctx dta Δ te)
      (generic-lemma-var dta v te)
  generic-lemma-var⊎trm dta {Δ} (inj₂ t) te =
    cong-ops-chain-var⊎trm-inj₂
      te (info .lhs dta) te (info .rhs dta)
      (generic-lemma-ctx dta Δ te)
      (generic-lemma-trm dta t te)
