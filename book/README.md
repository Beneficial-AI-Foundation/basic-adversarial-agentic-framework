# The book

The directory `book` holds the showcase of the package, a larger example
than the issues of `Adversarial/Examples.lean`. Its claims are 18 propositions of
H. S. Hall and S. R. Knight, "Higher Algebra", Fourth Edition, Macmillan,
1891. The scan is at https://archive.org/details/higheralgebraseq00hall. The
title page of the scan carries the year 1891, so the book is in the public
domain in the United States. Its status in other countries is not verified.
The evidence that the book saw wide use is weak and indirect. It consists of
reprints and library records in several countries, with no adoption figures.
The file `book/source.json` records the source and this evidence.

The file `book/claims.json` holds the claims. The text of each claim has four
parts. They are a line with the source, the definitions that the book prints
for the article, the statement that the book prints, and the sentence "State
the result of this article as a Lean theorem and prove it." The mathematical
notation is a transcription into plain text, such as `a^x` for a power. An
agent typed each statement from a page image of the scan. Two of the 18, Art. 40 and Art. 111,
have a second comparison with the page images. Five claims record, in the
field `gaps`, a condition that the book does not print, such as r ≠ 1 in
Art. 55. The agents do not see that field.

The directory `book/results` holds the results of two runs through the API
backend. The first run used a limit of 32000 tokens per reply. The second run
repeated the three claims that ended with an error, with a limit of 64000.

| Art. | Topic | Status | Supervisor rounds | Objections of the challenger |
| --- | --- | --- | --- | --- |
| 40 | Sum of an arithmetical progression | merged | 3 | 2 |
| 55 | Sum of a geometrical progression | merged | 1 | 1 |
| 57 | Sum to infinity of a geometrical progression | merged | 2 | 2 |
| 65 | The relation AH = G² between the three means | merged | 1 | 1 |
| 68 | Sum of the squares of the first n natural numbers | merged | 2 | 2 |
| 69 | Sum of the cubes of the first n natural numbers | merged | 1 | 1 |
| 111 | Solution of the quadratic equation | merged | 1 | 1 |
| 113 | Nature of the roots of the quadratic equation | merged, in the second run | 3 | 4 |
| 114 | Sum and product of the roots | merged | 2 | 2 |
| 163 | Binomial theorem for a positive integral index | merged | 1 | 2 |
| 204 | Logarithm of a product | merged | 1 | 1 |
| 205 | Logarithm of a fraction | merged | 2 | 2 |
| 206 | Logarithm of a power | merged | 1 | 2 |
| 246 | Properties of an inequality | merged | 2 | 1 |
| 250 | Arithmetic and geometric mean of two quantities | merged, in the second run | 3 | 2 |
| 253 Cor. | Arithmetic and geometric mean of n quantities | error, in both runs | | |
| 514 | Remainder of a division by x − a | merged | 1 | 1 |
| 514 Cor. | Its corollary | merged | 2 | 3 |

## The token limit and the second run

In the first run three claims ended with an error. Each time a reply of an
agent reached the limit of 32000 tokens, and the client raises an error on an
incomplete reply. The output tokens of a reply include the thinking of the
model.

The second run repeated those three claims with a limit of 64000 tokens. The
choice of that value rests on two measurements of the second run itself, which
recorded each call of an agent in `book/results/usage-ffi.md`.

1. The need. Five of the 16 replies of the prover held more than 32000 tokens.
   Four of them were complete, and the largest of those held 51100.
2. The ceiling. The client does not stream, and a request ends after 600
   seconds. The 11 replies of the prover above 15000 tokens arrived at 108 to
   156 tokens per second. Over all 16 replies the rate was 121. At the lowest
   rate, 600 seconds hold 64800 tokens. The one reply that reached 64000
   tokens took 549 seconds.

| Claim | Result of the second run | Largest reply of the prover |
| --- | --- | --- |
| Art. 113 | merged in the third supervisor round | 51100 tokens |
| Art. 250 | merged in the third supervisor round | 29744 tokens |
| Art. 253 Cor. | error. The third reply of the prover reached 64000 tokens after 549 seconds | 64000 tokens, incomplete |

Art. 253 Cor. remains without a result. A higher limit is not usable with the
present client, since a reply above about 64800 tokens can exceed the request
limit of 600 seconds. The claim needs a client that streams, a longer request
limit or shorter replies. No run tested any of the three.

In the second run the largest reply for Art. 250 held 29744 tokens, below the
old limit of 32000. The first run of that claim had failed at 32000. The
replies of the two runs differ, since the agents are not deterministic.

## Token usage of the second run

The run made 49 requests, all with HTTP status 200. It produced 435705 output
tokens in 3722 seconds of request time. The records hold output tokens only.
The first run wrote no usage records.

| Agent | Calls | Output tokens | Share | Largest reply | Mean reply | Tokens per second |
| --- | --- | --- | --- | --- | --- | --- |
| prover | 16 | 393081 | 90.2 % | 64000 | 24567 | 121 |
| challenger | 15 | 14259 | 3.3 % | 1847 | 950 | 85 |
| critic | 6 | 14096 | 3.2 % | 3174 | 2349 | 94 |
| defender | 6 | 9112 | 2.1 % | 2144 | 1518 | 92 |
| supervisor | 6 | 5157 | 1.2 % | 1027 | 859 | 83 |

| Claim | Calls | Output tokens | Request seconds | Tokens of the prover |
| --- | --- | --- | --- | --- |
| Art. 113 | 23 | 224201 | 1879 | 203938 in 7 replies |
| Art. 250 | 21 | 87471 | 785 | 66235 in 6 replies |
| Art. 253 Cor. | 5 | 124033 | 1058 | 122908 in 3 replies |

The prover produced nine tenths of the output tokens. Every other agent
stayed below 3200 tokens per reply.

## Fidelity of the accepted statements

Several accepted statements are abstract, since the Lean core library has no
real numbers. Art. 113 holds over a field of the core library with an order
structure that its file defines. Art. 250 holds over a class of ordered
fields that its file defines. Art. 111 holds over a field, with the hypotheses a ≠ 0 and
2 ≠ 0. Art. 204 holds for any operation with three assumed laws of a power.
Art. 57 states the sum to infinity through an inequality on integers. The
fidelity of each encoding rests on the judgment of the agents.

The test suite checks that each of the 17 accepted files still passes the
Lean check.
