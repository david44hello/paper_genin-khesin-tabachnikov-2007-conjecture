# Cryptographic Timestamp Proof — paper_genin-khesin-tabachnikov-2007-conjecture (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_genin-khesin-tabachnikov-2007-conjecture (v4)`
- **Proof Package Generated:** `2026-12-22 15:43:13 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `9da244063911fbb108c3c19c19acbd148d7197cb06af40ef1fb473524a52803c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:43:07 UTC** (signed by DigiCert, serial `0x23FBA60B11AED398B4ED19AA079354D9`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:43 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.pdf` | 485,363 | `1d29fb3a2e75261deb14824d154038e5b2bbd4ac344bd18ed5051a7b5589ff3b` |
| `fig4_energy_gap.tex` | 2,952 | `81f91a0903e0a0ced9abd57c37e0db62bdaa1233522155afd8e757d2b47fc34a` |
| `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4_source.zip` | 25,942 | `eaddb9886c6c032472b45e4f0fe15c118d1f16e35931df27e768e1410c7b81ea` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `9da244063911fbb108c3c19c19acbd148d7197cb06af40ef1fb473524a52803c`) at **`2026-12-22 15:43:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.pdf.tsr` certifies `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.pdf` (SHA-256 `1d29fb3a2e75261deb14824d154038e5b2bbd4ac344bd18ed5051a7b5589ff3b`) at **`2026-12-22 15:43:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `9da244063911fbb108c3c19c19acbd148d7197cb06af40ef1fb473524a52803c`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:43 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.pdf.ots` certifies `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.pdf` (SHA-256 `1d29fb3a2e75261deb14824d154038e5b2bbd4ac344bd18ed5051a7b5589ff3b`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:43 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25532765
- **GitHub:** https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25532765`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_genin-khesin-tabachnikov-2007-conjecture`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.pdf` and `Goel_Genin_Khesin_Tabachnikov_2007_Conjecture_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
