module OpsNotation where

record OpsNotation
  (A : Set)
  (B : (a : A) → Set)
  (C : (a : A) (b : B a) → Set)
  : Set where
  field
    _[_] : (a : A) (b : B a) → C a b
  infixl 25 _[_]

open OpsNotation ⦃ ... ⦄ public
