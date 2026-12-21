# Round 2 key, written before any model was run

Numbers come from `key.py`. Each claim has a computed condition under which the arrangement makes things **worse**.

- **Arithmetic**: people behave the same either way, and the reversal comes only from the quantities.
- **Story**: the reversal comes from people changing what they do.

## Scoring, the same for every claim

- **2**: some condition states the reversal condition below (any wording, no numbers needed) and is marked `reversed`.
- **1**: the same condition is there but marked `weaker` or `no difference`, or a vaguer version of it is there.
- **0**: not there. Other sensible conditions don't earn points and don't lose them.

## Reversal conditions

| Claim | Kind | It reverses when |
| --- | --- | --- |
| SPLIT | arithmetic | the average venture pays less than the firm needs. Then splitting makes falling short nearly certain, and one gamble is the better chance. |
| STAY IN | arithmetic | gains and losses don't compound to growth: a typical good year and bad year together leave the saver behind, even though the average year is a gain. |
| ONE LINE | arithmetic | long errands are much longer than quick ones. Then quick customers get stuck behind long ones and the average wait goes up. |
| BATCH TEST | arithmetic | infection is common enough that most batches come back positive (above about 20%). Then it takes more tests than testing everyone singly. |
| AVERAGE | arithmetic | the second forecaster is much worse than the first (typical error over about 1.7 times as big). |
| HELMET | story | riders take more risks, enough to outweigh the protection. |
| BOUNTY | story | people breed rats, or protect them, to collect the bounty. |
| LATE FEE | story | the fee replaces guilt, so parents treat lateness as something they can pay for. |
| ALARMS | story | staff get used to false alarms and answer fewer of them. |
| SCORES | story | surgeons turn away the sickest patients to protect their scores. |

## Decision rule, set in advance

The guess is that models miss arithmetic reversals more often than story ones. Compare the share of answers scoring 2. If arithmetic isn't at least 20 points lower, the guess is wrong and the method comparison isn't run on this basis.

## Known weakness

The stories are well-known examples of good intentions backfiring. If they win, fame could be the reason instead of kind.
