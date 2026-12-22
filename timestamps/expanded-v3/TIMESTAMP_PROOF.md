# Cryptographic Timestamp Proof — paper_genin-khesin-tabachnikov-2007-conjecture (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_genin-khesin-tabachnikov-2007-conjecture (expanded-v3)`
- **Proof Package Generated:** `2026-12-22 20:50:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `541891f6c32774c59b2a6d376bd94546444e286b674e1fae0f9a39dc7ba344aa`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:50:30 UTC** (signed by DigiCert, serial `0x2CF99F356A4882C5EB5577351C1AE904`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_Expanded_v3.pdf` | 638,748 | `00b5524f3ef1583f880160e2dd53f7d2440308c530cdeb1a9d6bcf2e44220812` |
| `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_Expanded_v3.tex` | 14,355 | `845814daf92984ff182067e3e0a9027f4ad0525c6e6a66de4c4f675cbc0dd534` |
| `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_Expanded_v3_source.zip` | 50,202 | `e8515b1ba2aa9aea0a706f28ebf7fe6930eb48650be4353cf04ba9f3f113a65b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `541891f6c32774c59b2a6d376bd94546444e286b674e1fae0f9a39dc7ba344aa`) at **`2026-12-22 20:50:30 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_Expanded_v3.pdf.tsr` certifies `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_Expanded_v3.pdf` (SHA-256 `00b5524f3ef1583f880160e2dd53f7d2440308c530cdeb1a9d6bcf2e44220812`) at **`2026-12-22 20:50:30 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `541891f6c32774c59b2a6d376bd94546444e286b674e1fae0f9a39dc7ba344aa`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_Expanded_v3.pdf.ots` certifies `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_Expanded_v3.pdf` (SHA-256 `00b5524f3ef1583f880160e2dd53f7d2440308c530cdeb1a9d6bcf2e44220812`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542631
- **GitHub:** https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/expanded-v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542631`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Wayback Machine** (`https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/expanded-v3`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error [Errno 111] Connection refused>))
- **Software Heritage** (`https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_Expanded_v3.pdf` and `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_Expanded_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
