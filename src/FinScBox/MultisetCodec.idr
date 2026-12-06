module FinScBox.MultisetCodec

import Data.List
import Data.Nat
import Decidable.Equality
import FinScBox.BoxInt
import FinScBox.Interfaces
import FinScBox.Box
import FinScBox.RecBox

%default total

--------------------------------------------------------------------------------
-- 1. CANONICAL MULTISET RENDERER (EXACT PARITY WITH `FinScBox.RecBox.show`)
--------------------------------------------------------------------------------

||| Canonical total renderer producing identical text to `FinScBox.RecBox.show`.
public export
renderRecBox : (RecBox BoxInt) -> String
renderRecBox = show

--------------------------------------------------------------------------------
-- 3. TOTAL FUELED PARSER OVER `List Char`
--------------------------------------------------------------------------------

||| Parses a single ASCII digit `0..9` directly to `Integer`.
public export
charToDigitInt : Char -> Maybe Integer
charToDigitInt '0' = Just 0
charToDigitInt '1' = Just 1
charToDigitInt '2' = Just 2
charToDigitInt '3' = Just 3
charToDigitInt '4' = Just 4
charToDigitInt '5' = Just 5
charToDigitInt '6' = Just 6
charToDigitInt '7' = Just 7
charToDigitInt '8' = Just 8
charToDigitInt '9' = Just 9
charToDigitInt _   = Nothing

public export
skipSpaces : List Char -> List Char
skipSpaces (' ' :: cs) = skipSpaces cs
skipSpaces cs          = cs

public export
parseDigitsAcc : Nat -> Integer -> Bool -> List Char -> Maybe (Integer, List Char)
parseDigitsAcc Z     acc hasDig cs = if hasDig then Just (acc, cs) else Nothing
parseDigitsAcc (S f) acc hasDig [] = if hasDig then Just (acc, []) else Nothing
parseDigitsAcc (S f) acc hasDig (c :: cs) =
  case charToDigitInt c of
    Just d  => parseDigitsAcc f (acc * 10 + d) True cs
    Nothing => if hasDig then Just (acc, c :: cs) else Nothing

public export
parseSignedInteger : Nat -> List Char -> Maybe (Integer, List Char)
parseSignedInteger fuel ('-' :: cs) =
  case parseDigitsAcc fuel 0 False cs of
    Just (mag, rest) => Just (-mag, rest)
    Nothing          => Nothing
parseSignedInteger fuel cs = parseDigitsAcc fuel 0 False cs

public export
parseBracketWeight : Nat -> List Char -> Maybe (BoxInt, List Char)
parseBracketWeight fuel ('[' :: cs) =
  case parseSignedInteger fuel (skipSpaces cs) of
    Just (v, rest1) =>
      case skipSpaces rest1 of
        (']' :: rest2) => Just (MkBoxInt v, rest2)
        _               => Nothing
    Nothing => Nothing
parseBracketWeight _ _ = Nothing

mutual
  public export
  parseEntriesFuel : Nat -> (RecBox BoxInt) -> List Char -> Maybe ((RecBox BoxInt), List Char)
  parseEntriesFuel Z _ _ = Nothing
  parseEntriesFuel (S fuel) acc cs =
    case skipSpaces cs of
      ('}' :: rest) => Just (acc, rest)
      other =>
        case parseRecBoxFuel fuel other of
          Just (keyM, rest1) =>
            case skipSpaces rest1 of
              (':' :: rest2) =>
                case parseBracketWeight fuel (skipSpaces rest2) of
                  Just (w, rest3) =>
                    let nextAcc = addAtKeyRecBox keyM w acc
                    in case skipSpaces rest3 of
                         (',' :: more) => parseEntriesFuel fuel nextAcc more
                         ('}' :: rest4) => Just (nextAcc, rest4)
                         _ => Nothing
                  Nothing => Nothing
              _ => Nothing
          Nothing => Nothing

  public export
  parseRecBoxFuel : Nat -> List Char -> Maybe ((RecBox BoxInt), List Char)
  parseRecBoxFuel Z _ = Nothing
  parseRecBoxFuel (S fuel) cs =
    case skipSpaces cs of
      ('[' :: rest) =>
        case skipSpaces rest of
          (']' :: more) => Just (emptyRecBox, more)
          _             => Nothing
      ('{' :: rest) =>
        case skipSpaces rest of
          ('}' :: more) => Just (emptyRecBox, more)
          other         => parseEntriesFuel fuel emptyRecBox other
      _ => Nothing

||| Parses canonical `Show` / `renderRecBox` text into a `(RecBox BoxInt)`.
||| All keys are consolidated via `addAtKeyBox` so AVL ordering and zero-pruning are enforced.
public export
parseRecBox : String -> Maybe (RecBox BoxInt)
parseRecBox s =
  let chars = unpack s
  in case parseRecBoxFuel (S (length chars)) chars of
       Just (m, rest) =>
         case skipSpaces rest of
           [] => Just m
           _  => Nothing
       Nothing => Nothing

--------------------------------------------------------------------------------
-- 4. CONSTRUCTIVIST `Dec` RECOGNIZER (`recognition-rule.md`)
--------------------------------------------------------------------------------

public export
isValidRecBoxText : String -> Bool
isValidRecBoxText s = isJust (parseRecBox s)

||| Total constructivist `Dec` recognizer certifying a serialized string parses cleanly.
public export
recognizeRecBoxText : (s : String) -> Dec (isValidRecBoxText s = True)
recognizeRecBoxText = recognizeBy isValidRecBoxText

||| Decodes serialized multiset text and certifies recursive AVL canonical invariants.
public export
decodeCanonicalRecBox : (s : String) -> Maybe (Subset (RecBox BoxInt) (\m => isCanonicalRecBox m = True))
decodeCanonicalRecBox s =
  case parseRecBox s of
    Nothing => Nothing
    Just m  => toCanonicalRecBox m

--------------------------------------------------------------------------------
-- 5. COMPILE-TIME QTT 0 CODEC ROUND-TRIP PROOFS
--------------------------------------------------------------------------------

public export
0 prfRenderEmpty :
  FinScBox.MultisetCodec.renderRecBox FinScBox.RecBox.emptyRecBox = "[]"
prfRenderEmpty = Refl

public export
0 prfCodecRoundTripVacuum :
  (case FinScBox.MultisetCodec.parseRecBox
          (FinScBox.MultisetCodec.renderRecBox FinScBox.RecBox.emptyRecBox) of
     Just m  => m == FinScBox.RecBox.emptyRecBox
     Nothing => False) = True
prfCodecRoundTripVacuum = Refl

public export
0 prfCodecRoundTripBlack1 :
  (let b1 = FinScBox.RecBox.scalarKeyRecBox 1
   in case FinScBox.MultisetCodec.parseRecBox
             (FinScBox.MultisetCodec.renderRecBox b1) of
        Just m  => m == b1
        Nothing => False) = True
prfCodecRoundTripBlack1 = Refl

public export
0 prfCodecRoundTripNeg1 :
  (let r1 = FinScBox.RecBox.scalarKeyRecBox (-1)
   in case FinScBox.MultisetCodec.parseRecBox
             (FinScBox.MultisetCodec.renderRecBox r1) of
        Just m  => m == r1
        Nothing => False) = True
prfCodecRoundTripNeg1 = Refl
