module TT.SyntacticLemmas where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import OpsNotation
open import TT.Syntax
open import TT.Ops
open import TT.HEqLemmas
open import TT.Telescope
open import TT.OpsChain

open import TT.SyntacticLemmas.Statement

{- *** -}

ops-lemmas-ctx
  : (stage : LemmaStage)
  → (Δ : Ctx)
  → {Γ : Ctx} (dta : LemmaData Γ stage)
  → (te : Telescope Γ Δ)
  → Δ [ tele te (data-lhs dta) ]
  ≅ Δ [ tele te (data-rhs dta) ]

ops-lemmas-var
  : (stage : LemmaStage)
  → {Δ : Ctx} (v : Var Δ)
  → {Γ : Ctx} (dta : LemmaData Γ stage)
  → (te : Telescope Γ Δ)
  → v [ tele te (data-lhs dta) ]
  ≅ v [ tele te (data-rhs dta) ]

ops-lemmas-typ
  : (stage : LemmaStage)
  → {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (dta : LemmaData Γ stage)
  → (te : Telescope Γ Δ)
  → A [ tele te (data-lhs dta) ]
  ≅ A [ tele te (data-rhs dta) ]

ops-lemmas-trm
  : (stage : LemmaStage)
  → {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (dta : LemmaData Γ stage)
  → (te : Telescope Γ Δ)
  → t [ tele te (data-lhs dta) ]
  ≅ t [ tele te (data-rhs dta) ]

ops-lemmas-var⊎trm
  : (stage : LemmaStage)
  → {Δ : Ctx} (x : Var Δ ⊎ Trm Δ)
  → {Γ : Ctx} (dta : LemmaData Γ stage)
  → (te : Telescope Γ Δ)
  → x [ tele te (data-lhs dta) ]
  ≅ x [ tele te (data-rhs dta) ]

ops-lemmas-ctx stage Γ dta 𝟙 with stage | dta
... | NxtWkn  | nxt-wkn σ T       = refl
... | NxtSub  | nxt-sub σ T       = refl
... | NxtRew  | nxt-rew σ T       = refl
... | WknSub  | wkn-sub   T u     = refl
... | SubWkn  | sub-wkn σ T u     = refl
... | SubSub  | sub-sub σ T u     = refl
... | SubRew  | sub-rew σ T u     = refl
... | WknRew  | wkn-rew T₁ T₂     = refl
... | RewWkn  | rew-wkn σ T₁ T₂   = refl
... | RewSub  | rew-sub σ T₁ T₂   = refl
... | RewRew  | rew-rew σ T₁ T₂   = refl
... | RewId   | rew-id T          = refl
... | RewComp | rew-comp T₁ T₂ T₃ = refl
ops-lemmas-ctx stage (Γ , A) dta (te , A) =
  cong-ops-chain-ctx-,
    te (data-lhs dta)
    te (data-rhs dta)
    (ops-lemmas-ctx stage Γ dta te)
    (ops-lemmas-typ stage A dta te)

ops-lemmas-var stage z dta 𝟙
               with stage | dta
... | NxtWkn  | nxt-wkn σ T       = refl
... | NxtSub  | nxt-sub σ T       = refl
... | NxtRew  | nxt-rew σ T       = refl
... | WknSub  | wkn-sub   T u     = refl
... | SubWkn  | sub-wkn σ T u     = refl
... | SubSub  | sub-sub σ T u     = refl
... | SubRew  | sub-rew σ T u     = refl
... | WknRew  | wkn-rew T₁ T₂     = refl
... | RewWkn  | rew-wkn σ T₁ T₂   = refl
... | RewSub  | rew-sub σ T₁ T₂   = refl
... | RewRew  | rew-rew σ T₁ T₂   = refl
... | RewId   | rew-id T          = refl
... | RewComp | rew-comp T₁ T₂ T₃ = refl
ops-lemmas-var stage (s v) dta 𝟙
               with stage | dta
... | NxtWkn | nxt-wkn σ T   = refl
... | NxtSub | nxt-sub σ T   = refl
... | NxtRew | nxt-rew σ T   = refl
... | WknSub | wkn-sub   T u = refl
... | SubWkn | sub-wkn σ T u = refl
... | SubSub | sub-sub σ T u =
  begin
    v [ σ ]
  ≅⟨ ops-lemmas-var⊎trm WknSub (v [ σ ]) (wkn-sub (T [ σ ]) (u [ σ ])) 𝟙 ⟨
    v [ σ ] [ wkn (T [ σ ]) ] [ sub (u [ σ ]) ]
  ∎
... | SubRew  | sub-rew σ T u   = refl
... | WknRew  | wkn-rew T₁ T₂   = refl
... | RewWkn  | rew-wkn σ T₁ T₂ = refl
... | RewSub  | rew-sub σ T₁ T₂ =
  begin
    v [ σ ] [ wkn (T₂ [ σ ]) ]
  ≅⟨ ops-lemmas-var⊎trm WknRew (v [ σ ]) (wkn-rew (T₁ [ σ ]) (T₂ [ σ ])) 𝟙 ⟨
    v [ σ ] [ wkn (T₁ [ σ ]) ] [ rew (T₁ [ σ ]) (T₂ [ σ ]) ]
  ∎
... | RewRew  | rew-rew σ T₁ T₂   = refl
... | RewId   | rew-id T          = refl
... | RewComp | rew-comp T₁ T₂ T₃ = refl
ops-lemmas-var stage z     dta (te , A) =
  cong-ops-chain-var-z
    te (data-lhs dta)
    te (data-rhs dta)
    (ops-lemmas-ctx stage _ dta te)
    (ops-lemmas-typ stage A dta te)
ops-lemmas-var stage (s v) dta (te , A) with stage | dta
... | NxtWkn | nxt-wkn σ T =
  ≅-var⊎trm-inj₁
    (≅-ctx-, (ops-lemmas-ctx NxtWkn _ (nxt-wkn σ T) te) (ops-lemmas-typ NxtWkn A (nxt-wkn σ T) te))
    (≅-var-s (ops-lemmas-ctx NxtWkn _ (nxt-wkn σ T) te) (ops-lemmas-typ NxtWkn A (nxt-wkn σ T) te)
             (inj-var⊎trm-inj₁ (ops-lemmas-ctx NxtWkn _ (nxt-wkn σ T) te) (ops-lemmas-var NxtWkn v (nxt-wkn σ T) te)))
... | NxtSub | nxt-sub σ T =
  begin
    v [ tele te (wkn T) ]
      [ tele (te [ wkn T ]) (σ , T) ]
      [ wkn (A [ tele te (wkn T) ]
               [ tele (te [ wkn T ]) (σ , T) ]) ]
  ≅⟨ ≅-ops-var⊎trm (ops-lemmas-ctx NxtSub _ (nxt-sub σ T) te)
                   (ops-lemmas-var NxtSub v (nxt-sub σ T) te)
                   (≅-ops-wkn (ops-lemmas-ctx NxtSub _ (nxt-sub σ T) te) (ops-lemmas-typ NxtSub A (nxt-sub σ T) te)) ⟩
    v [ tele te σ ]
      [ tele (te [ σ ]) (wkn (T [ σ ])) ]
      [ wkn (A [ tele te σ ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]) ]
  ≅⟨ ops-lemmas-var⊎trm NxtWkn (v [ tele te σ ]) (nxt-wkn (tele (te [ σ ]) (wkn (T [ σ ]))) (A [ tele te σ ])) 𝟙 ⟨
    v [ tele te σ ]
      [ wkn (A [ tele te σ ]) ]
      [ tele (te [ σ ]) (wkn (T [ σ ])) , A [ tele te σ ] ]
  ∎
... | NxtRew | nxt-rew σ T =
  ≅-var⊎trm-inj₁
    (≅-ctx-, (ops-lemmas-ctx NxtRew _ (nxt-rew σ T) te) (ops-lemmas-typ NxtRew A (nxt-rew σ T) te))
    (≅-var-s (ops-lemmas-ctx NxtRew _ (nxt-rew σ T) te) (ops-lemmas-typ NxtRew A (nxt-rew σ T) te)
             (inj-var⊎trm-inj₁ (ops-lemmas-ctx NxtRew _ (nxt-rew σ T) te) (ops-lemmas-var NxtRew v (nxt-rew σ T) te)))
... | WknSub | wkn-sub T u =
  begin
    v [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]
      [ wkn (A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (sub u) ]) ]
  ≅⟨ ≅-ops-var⊎trm (ops-lemmas-ctx WknSub _ (wkn-sub T u) te) (ops-lemmas-var WknSub v (wkn-sub T u) te)
                   (≅-ops-wkn (ops-lemmas-ctx WknSub _ (wkn-sub T u) te) (ops-lemmas-typ WknSub A (wkn-sub T u) te)) ⟩
    inj₁ v
      [ wkn A ]
  ∎
... | SubWkn | sub-wkn σ T u =
  begin
    v [ tele te (sub u) ]
      [ wkn (A [ tele te (sub u) ]) ]
      [ tele (te [ sub u ]) σ , A [ tele te (sub u) ] ]
  ≅⟨ ops-lemmas-var⊎trm NxtWkn (v [ tele te (sub u) ]) (nxt-wkn (tele (te [ sub u ]) σ) (A [ tele te (sub u) ])) 𝟙 ⟩
    v [ tele te (sub u) ]
      [ tele (te [ sub u ]) σ ]
      [ wkn (A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]) ]
  ≅⟨ ≅-ops-var⊎trm (ops-lemmas-ctx SubWkn _ (sub-wkn σ T u) te)
                   (ops-lemmas-var SubWkn v (sub-wkn σ T u) te)
                   (≅-ops-wkn (ops-lemmas-ctx SubWkn _ (sub-wkn σ T u) te)
                              (ops-lemmas-typ SubWkn A (sub-wkn σ T u) te)) ⟩
    v [ tele te (σ , T) ]
      [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
      [ wkn (A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]) ]
  ∎
... | SubSub | sub-sub σ T u =
  begin
    v [ tele te (sub u) ]
      [ wkn (A [ tele te (sub u) ]) ]
      [ tele (te [ sub u ]) σ , A [ tele te (sub u) ] ]
  ≅⟨ ops-lemmas-var⊎trm NxtSub (v [ tele te (sub u) ]) (nxt-sub (tele (te [ sub u ]) σ) (A [ tele te (sub u) ])) 𝟙 ⟩
    v [ tele te (sub u) ]
      [ tele (te [ sub u ]) σ ]
      [ wkn (A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]) ]
  ≅⟨ ≅-ops-var⊎trm (ops-lemmas-ctx SubSub _ (sub-sub σ T u) te)
                   (ops-lemmas-var SubSub v (sub-sub σ T u) te)
                   (≅-ops-wkn (ops-lemmas-ctx SubSub _ (sub-sub σ T u) te)
                              (ops-lemmas-typ SubSub A (sub-sub σ T u) te)) ⟩
    v [ tele te (σ , T) ]
      [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
      [ wkn (A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]) ]
  ≅⟨ ops-lemmas-var⊎trm NxtSub (v [ tele te (σ , T) ]) (nxt-sub (tele (te [ σ , T ]) (sub (u [ σ ]))) (A [ tele te (σ , T) ])) 𝟙 ⟨
    v [ tele te (σ , T) ]
      [ wkn (A [ tele te (σ , T) ]) ]
      [ tele (te [ σ , T ]) (sub (u [ σ ])) , A [ tele te (σ , T) ] ]
  ∎
... | SubRew | sub-rew σ T u =
  begin
    v [ tele te (sub u) ]
      [ wkn (A [ tele te (sub u) ]) ]
      [ tele (te [ sub u ]) σ , A [ tele te (sub u) ] ]
  ≅⟨ ops-lemmas-var⊎trm NxtRew (v [ tele te (sub u) ]) (nxt-rew (tele (te [ sub u ]) σ) (A [ tele te (sub u) ])) 𝟙 ⟩
    v [ tele te (sub u) ]
      [ tele (te [ sub u ]) σ ]
      [ wkn (A [ tele te (sub u) ] [ tele (te [ sub u ]) σ ]) ]
  ≅⟨ ≅-ops-var⊎trm (ops-lemmas-ctx SubRew _ (sub-rew σ T u) te)
                   (ops-lemmas-var SubRew v (sub-rew σ T u) te)
                   (≅-ops-wkn (ops-lemmas-ctx SubRew _ (sub-rew σ T u) te)
                              (ops-lemmas-typ SubRew A (sub-rew σ T u) te)) ⟩
    v [ tele te (σ , T) ]
      [ tele (te [ σ , T ]) (sub (u [ σ ])) ]
      [ wkn (A [ tele te (σ , T) ] [ tele (te [ σ , T ]) (sub (u [ σ ])) ]) ]
  ∎
... | WknRew  | wkn-rew T₁ T₂ =
  ≅-var⊎trm-inj₁ (≅-ctx-, (ops-lemmas-ctx WknRew _ (wkn-rew T₁ T₂) te)
                          (ops-lemmas-typ WknRew A (wkn-rew T₁ T₂) te))
                 (≅-var-s (ops-lemmas-ctx WknRew _ (wkn-rew T₁ T₂) te)
                          (ops-lemmas-typ WknRew A (wkn-rew T₁ T₂) te)
                          (inj-var⊎trm-inj₁ (ops-lemmas-ctx WknRew _ (wkn-rew T₁ T₂) te)
                                            (ops-lemmas-var WknRew v (wkn-rew T₁ T₂) te)))
... | RewWkn  | rew-wkn σ T₁ T₂ =
  ≅-var⊎trm-inj₁ (≅-ctx-, (ops-lemmas-ctx RewWkn _ (rew-wkn σ T₁ T₂) te)
                          (ops-lemmas-typ RewWkn A (rew-wkn σ T₁ T₂) te))
                 (≅-var-s (ops-lemmas-ctx RewWkn _ (rew-wkn σ T₁ T₂) te)
                          (ops-lemmas-typ RewWkn A (rew-wkn σ T₁ T₂) te)
                          (inj-var⊎trm-inj₁ (ops-lemmas-ctx RewWkn _ (rew-wkn σ T₁ T₂) te)
                                            (ops-lemmas-var RewWkn v (rew-wkn σ T₁ T₂) te)))
... | RewSub  | rew-sub σ T₁ T₂ =
  begin
    v [ tele te (rew T₁ T₂) ]
      [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
      [ wkn (A [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]) ]
  ≅⟨ ≅-ops-var⊎trm (ops-lemmas-ctx RewSub _ (rew-sub σ T₁ T₂) te)
                   (ops-lemmas-var RewSub v (rew-sub σ T₁ T₂) te)
                   (≅-ops-wkn (ops-lemmas-ctx RewSub _ (rew-sub σ T₁ T₂) te)
                              (ops-lemmas-typ RewSub _ (rew-sub σ T₁ T₂) te)) ⟩
    v [ tele te (σ , T₁) ]
      [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
      [ wkn (A [ tele te (σ , T₁) ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]) ]
  ≅⟨ ops-lemmas-var⊎trm NxtRew (v [ tele te (σ , T₁) ]) (nxt-rew (tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ]))) (A [ tele te (σ , T₁) ])) 𝟙 ⟨
    v [ tele te (σ , T₁) ]
      [ wkn (A [ tele te (σ , T₁) ]) ]
      [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) , A [ tele te (σ , T₁) ] ]
  ∎
... | RewRew  | rew-rew σ T₁ T₂ =
  ≅-var⊎trm-inj₁ (≅-ctx-, (ops-lemmas-ctx RewRew _ (rew-rew σ T₁ T₂) te)
                          (ops-lemmas-typ RewRew A (rew-rew σ T₁ T₂) te))
                 (≅-var-s (ops-lemmas-ctx RewRew _ (rew-rew σ T₁ T₂) te)
                          (ops-lemmas-typ RewRew A (rew-rew σ T₁ T₂) te)
                          (inj-var⊎trm-inj₁ (ops-lemmas-ctx RewRew _ (rew-rew σ T₁ T₂) te)
                                            (ops-lemmas-var RewRew v (rew-rew σ T₁ T₂) te)))
... | RewId   | rew-id T =
  ≅-var⊎trm-inj₁ (≅-ctx-, (ops-lemmas-ctx RewId _ (rew-id T) te)
                          (ops-lemmas-typ RewId _ (rew-id T) te))
                 (≅-var-s (ops-lemmas-ctx RewId _ (rew-id T) te)
                          (ops-lemmas-typ RewId _ (rew-id T) te)
                          (inj-var⊎trm-inj₁ (ops-lemmas-ctx RewId _ (rew-id T) te)
                                            (ops-lemmas-var RewId v (rew-id T) te)))
... | RewComp | rew-comp T₁ T₂ T₃ =
  ≅-var⊎trm-inj₁ (≅-ctx-, (ops-lemmas-ctx RewComp _ (rew-comp T₁ T₂ T₃) te)
                          (ops-lemmas-typ RewComp _ (rew-comp T₁ T₂ T₃) te))
                 (≅-var-s (ops-lemmas-ctx RewComp _ (rew-comp T₁ T₂ T₃) te)
                          (ops-lemmas-typ RewComp _ (rew-comp T₁ T₂ T₃) te)
                          (inj-var⊎trm-inj₁ (ops-lemmas-ctx RewComp _ (rew-comp T₁ T₂ T₃) te)
                                            (ops-lemmas-var RewComp v (rew-comp T₁ T₂ T₃) te)))

ops-lemmas-typ stage (Π A F) dta te =
  cong-ops-chain-typ-Π
    te (data-lhs dta)
    te (data-rhs dta)
    (ops-lemmas-ctx stage _ dta te)
    (ops-lemmas-typ stage A dta te)
    (ops-lemmas-typ stage F dta (te , A))
ops-lemmas-typ stage U       dta te =
  cong-ops-chain-typ-U
    te (data-lhs dta)
    te (data-rhs dta)
    (ops-lemmas-ctx stage _ dta te)
ops-lemmas-typ stage (E t)   dta te =
  cong-ops-chain-typ-E
    te (data-lhs dta)
    te (data-rhs dta)
    (ops-lemmas-ctx stage _ dta te)
    (ops-lemmas-trm stage t dta te)

ops-lemmas-trm stage (` A v)     dta te =
  cong-ops-chain-trm-`
    te (data-lhs dta)
    te (data-rhs dta)
    (ops-lemmas-ctx stage _ dta te)
    (ops-lemmas-typ stage A dta te)
    (ops-lemmas-var stage v dta te)
ops-lemmas-trm stage (ƛ A F f)   dta te =
  cong-ops-chain-trm-ƛ
    te (data-lhs dta)
    te (data-rhs dta)
    (ops-lemmas-ctx stage _ dta te)
    (ops-lemmas-typ stage A dta te)
    (ops-lemmas-typ stage F dta (te , A))
    (ops-lemmas-trm stage f dta (te , A))
ops-lemmas-trm stage (· A F f t) dta te =
  cong-ops-chain-trm-·
    te (data-lhs dta)
    te (data-rhs dta)
    (ops-lemmas-ctx stage _ dta te)
    (ops-lemmas-typ stage A dta te)
    (ops-lemmas-typ stage F dta (te , A))
    (ops-lemmas-trm stage f dta te)
    (ops-lemmas-trm stage t dta te)

ops-lemmas-var⊎trm stage (inj₁ v) dta te =
  cong-ops-chain-var⊎trm-inj₁
    te (data-lhs dta)
    te (data-rhs dta)
    (ops-lemmas-ctx stage _ dta te)
    (ops-lemmas-var stage v dta te)
ops-lemmas-var⊎trm stage (inj₂ t) dta te =
  cong-ops-chain-var⊎trm-inj₂
    te (data-lhs dta)
    te (data-rhs dta)
    (ops-lemmas-ctx stage _ dta te)
    (ops-lemmas-trm stage t dta te)
